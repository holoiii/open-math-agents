#include <algorithm>
#include <immintrin.h>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Mask = __uint128_t;
using U64 = std::uint64_t;
Mask bit(int i) {return Mask(1)<<i;}
int card(Mask m) {return __builtin_popcountll((U64)m)+__builtin_popcountll((U64)(m>>64));}
int first(Mask m) {return (U64)m?__builtin_ctzll((U64)m):64+__builtin_ctzll((U64)(m>>64));}
int take(Mask& m) {int v=first(m);m&=m-1;return v;}
int d=7,N=128,M=50,r=6;
U64 budget=10000000, nodes=0, rejectDegree=0, rejectCard=0, rejectCycle=0, rejectConn=0;
Mask all, side[2],nb[128],zero[7],one[7],answer=0;
std::vector<std::pair<Mask,Mask>> seeds;
Mask adj(Mask x) {
    Mask res=0;
    for(int j=0;j<d;j++) res|=((x&zero[j])<<(1<<j))|((x&one[j])>>(1<<j));
    return res;
}
Mask flood(Mask set,Mask start) {
    Mask cur=start;
    while(true){Mask next=cur|(adj(cur)&set);if(next==cur)return cur;cur=next;}
}
struct State {Mask yes, no;};
struct Face {Mask m;int flip;};
std::vector<std::vector<Face>> packs;
std::array<unsigned,65536> trit,upper;
std::vector<unsigned short> local;
int faceLimit=100, faceMode=0;
U64 rejectFace=0;
unsigned short score(int a,int b){return (a+b+1)|((2*a+b+1)<<5)|((a+2*b+1)<<10);}
unsigned short mergeScore(unsigned a,unsigned b){return std::max(a&31,b&31)|(std::max((a>>5)&31,(b>>5)&31)<<5)|(std::max(a>>10,b>>10)<<10);}
unsigned parity16=0;
void setupFaces(){
 for(int i=0;i<16;i++)if(__builtin_parity(i))parity16|=1u<<i;
 std::array<unsigned,16> np;
 for(int i=0;i<16;i++){np[i]=0;for(int j=0;j<4;j++)np[i]|=1u<<(i^(1<<j));}
 std::vector<int> pow3={1};for(int j=0;j<16;j++)pow3.push_back(pow3.back()*3);
 for(unsigned m=1;m<65536;m++){unsigned v=__builtin_ctz(m);trit[m]=trit[m&(m-1)]+pow3[v];}
 if(faceMode>=2)local.assign(pow3[16],0);
 for(unsigned m=0;m<65536;m++){
   bool ok=true;for(unsigned x=m;x;x&=x-1)if(__builtin_popcount(np[__builtin_ctz(x)]&m)>2){ok=false;break;}
   for(unsigned rest=m;ok&&rest;){
    unsigned cmp=rest&-rest,cur=cmp;bool end=false;while(cur){int v=__builtin_ctz(cur);cur&=cur-1;unsigned ab=np[v]&m;end|=__builtin_popcount(ab)<2;unsigned add=ab&~cmp;cmp|=add;cur|=add;}if(!end)ok=false;rest&=~cmp;
   }
   if(ok){int a=__builtin_popcount(m&~parity16),b=__builtin_popcount(m&parity16);upper[m]=score(a,b);}
   if(!local.empty())local[trit[m]+2*trit[m^65535]]=upper[m];
 }
 if(!local.empty()){
   // Fill all ternary words whose next digit is undecided. Ones and twos at that
   // position contribute exactly the two possibilities for its vertex.
   for(int j=0;j<16;j++){
     int p=pow3[j];for(int h=0;h<pow3[16];h+=3*p){
       for(int k=0;k<p;k++)local[h+k]=mergeScore(local[h+k+p],local[h+k+2*p]);}
   }
 }
 for(int bit=0;bit<16;bit++)for(unsigned m=0;m<65536;m++)if(m&(1<<bit))upper[m]=mergeScore(upper[m],upper[m^(1<<bit)]);
 for(unsigned dirs=0;dirs<(1u<<d);dirs++){
    if(__builtin_popcount(dirs)!=4)continue;std::vector<Face> l;
    for(int off=0;off<N;off++)if(!(off&dirs)){Mask m=0;for(int w=0;w<N;w++)if((w&~dirs)==off)m|=bit(w);l.push_back({m,__builtin_parity(off)});}
    packs.push_back(l);
 }
}
unsigned packFace(Mask x,Mask m){
 U64 a=m,b=m>>64;
 if(!b)return _pext_u64((U64)x,a);
 if(!a)return _pext_u64((U64)(x>>64),b);
 return _pext_u64((U64)x,a)|(_pext_u64((U64)(x>>64),b)<<8);
}
bool faceBound(const State&s){
 for(int i=0;i<std::min((int)packs.size(),faceLimit);i++){
    unsigned sum=0,c1=0,c2=0;
    for(Face f:packs[i]){
      unsigned no=packFace(s.no,f.m);unsigned v;
      if(local.empty())v=upper[no^65535];
      else v=local[trit[packFace(s.yes,f.m)]+2*trit[no]];
      if(!v)return false;
      sum+=(v&31)-1;
      c1+=(f.flip?v>>10:(v>>5)&31)-1;
      c2+=(f.flip?(v>>5)&31:v>>10)-1;
    }
    if(sum<M||c1<3*M/2||c2<3*M/2)return false;
 }
 return true;
}
bool close(State &s) {
    while(true){
        Mask de=0,in=0,unk=all&~(s.yes|s.no);
        for(int v=0;v<N;v++){
            int y=card(nb[v]&s.yes),u=card(nb[v]&unk);
            if(y>r){rejectDegree++;return false;}
            if(y==r)de|=nb[v]&unk;
            if(s.no&bit(v)) continue;
            if(y>2||y+u<2){
                if(s.yes&bit(v)){rejectDegree++;return false;}
                de|=bit(v);
            }else if(s.yes&bit(v)){
                if(y==2)de|=nb[v]&unk;
                if(y+u==2)in|=nb[v]&unk;
            }
        }
        for(int e=0;e<=1;e++){
            int mine=card(s.yes&side[e]), cap=card(side[e]&~s.no), need=std::max(M/2,card(s.yes&side[1-e]));
            if(cap<need){rejectCard++;return false;}
            if(cap==need)in|=unk&side[e];
            if(mine==card(side[1-e]&~s.no))de|=unk&side[e];
        }
        if(de&in){rejectDegree++;return false;}
        if(de|in){s.yes|=in;s.no|=de;continue;}
        Mask live=all&~s.no;
        Mask con=flood(live,s.yes&(-s.yes));
        if(s.yes&~con){rejectConn++;return false;}
        if(con!=live){s.no|=live&~con;continue;}
        int ymin=card(s.yes);
        Mask rest=s.yes;
        while(rest){
            Mask group=flood(s.yes,rest&(-rest));rest&=~group;
            int sz=card(group);if(sz<4)continue;
            bool closed=true;
            for(Mask a=group;a;)if(card(nb[take(a)]&group)!=2){closed=false;break;}
            if(closed){
                if(sz==ymin&&sz>=M)answer=group;
                rejectCycle++;return false;
            }
        }
        if(faceMode && !faceBound(s)){rejectFace++;return false;}
        return true;
    }
}
// Integrate completed endpoint choices at one selected vertex at a time.
void dfs(State s) {
    if(answer||nodes>=budget)return;
    nodes++;
    if(!close(s))return;
    Mask unk=all&~(s.no|s.yes), best=0;int choose=0, minWays=100,maxValue=-1;
    for(Mask a=s.yes;a;){
        int v=take(a), y=card(nb[v]&s.yes),need=2-y;
        if(!need)continue;
        Mask can=nb[v]&unk;int z=card(can);int ways=need==1?z:z*(z-1)/2;
        int value=0;for(Mask h=can;h;){int t=take(h);value+=2*card(s.yes&nb[t])+card(nb[t]&s.no);}
        if(ways<minWays||(ways==minWays&&value>maxValue)){minWays=ways;maxValue=value;best=can;choose=need;}
    }
    if(!best){std::cerr<<"incomplete state\n";std::abort();}
    for(Mask l=best;l && !answer && nodes<budget;){
        Mask x=bit(take(l));
        if(choose==1)dfs({s.yes|x,s.no|(best^x)});
        else for(Mask k=l;k && !answer && nodes<budget;){Mask c=x|bit(take(k));dfs({s.yes|c,s.no|(best^c)});}
    }
}
std::vector<std::vector<int>> partitions(int s,int max){
    if(!s)return {{}};
    std::vector<std::vector<int>> ans;
    for(int x=std::min(s,max);x>=1;x--)for(auto p:partitions(s-x,x)){p.insert(p.begin(),x);ans.push_back(p);}
    return ans;
}
void makeSeeds() {
   int b=d-r;
   for(auto part:partitions(r,r)){
        if(b<2&&std::find(part.begin(),part.end(),1)!=part.end())continue;
        std::vector<std::vector<int>> rowOptions;
        for(auto len:part){
            std::vector<int> opts;
            if(len==1){for(int x=0;x<b;x++)for(int y=x+1;y<b;y++)opts.push_back((1<<x)|(1<<y));}
            else{for(int x=0;x<b;x++)for(int y=x;y<b;y++)opts.push_back(x*8+y);}
            rowOptions.push_back(opts);
        }
        std::set<std::vector<int>> seen;
        std::vector<int> row;
        std::function<void(int)> go=[&](int p){
            if(p<(int)part.size()){
                for(int h:rowOptions[p]){if(p&&part[p]==part[p-1]&&h<row.back())continue;row.push_back(h);go(p+1);row.pop_back();}
                return;
            }
            std::vector<int> perm;for(int j=0;j<b;j++)perm.push_back(j);
            std::vector<int> representative=row;
            do{
                std::vector<int> z;
                for(int j=0;j<(int)part.size();j++){
                    int h=row[j];
                    if(part[j]==1){int w=0;for(int a=0;a<b;a++)if((h>>a)&1)w|=1<<perm[a];z.push_back(w);}
                    else {int x=perm[h/8],y=perm[h%8];z.push_back(8*std::min(x,y)+std::max(x,y));}
                }
                int lo=0;while(lo<(int)part.size()){int hi=lo+1;while(hi<(int)part.size()&&part[hi]==part[lo])hi++;std::sort(z.begin()+lo,z.begin()+hi);lo=hi;}
                representative=std::min(representative,z);
            }while(std::next_permutation(perm.begin(),perm.end()));
            if(!seen.insert(representative).second)return;
            Mask yes=0,no=bit(0);int off=0;
            for(int j=0;j<d;j++){if(j<r)yes|=bit(1<<j);else no|=bit(1<<j);}
            Mask fixed=0,yes2=0;
            for(int j=0;j<r;j++)for(int i=j+1;i<d;i++)fixed|=bit((1<<j)|(1<<i));
            for(int j=0;j<(int)part.size();j++){
                int len=part[j],h=representative[j];
                for(int i=0;i+1<len;i++)yes2|=bit((1<<(off+i))|(1<<(off+i+1)));
                if(len==1){for(int i=0;i<b;i++)if((h>>i)&1)yes2|=bit((1<<off)|(1<<(i+r)));}
                else {yes2|=bit((1<<off)|(1<<(r+h/8)));yes2|=bit((1<<(off+len-1))|(1<<(r+h%8)));}
                off+=len;
            }
            seeds.push_back({yes|yes2,no|(fixed^yes2)});
        };
        go(0);
    }
}
int main(int argc,char**argv){
 if(argc>1)d=std::atoi(argv[1]);if(argc>2)M=std::atoi(argv[2]);if(argc>3)r=std::atoi(argv[3]);
 if(argc>4)budget=std::strtoull(argv[4],nullptr,10);int lo=argc>5?std::atoi(argv[5]):0,hi=argc>6?std::atoi(argv[6]):100000;
 N=1<<d;all=N==128?~Mask(0):bit(N)-1;
 for(int v=0;v<N;v++){side[__builtin_parity(v)]|=bit(v);for(int k=0;k<d;k++){nb[v]|=bit(v^(1<<k));((v>>k)&1?one[k]:zero[k])|=bit(v);}}
 makeSeeds();std::cout<<"dimension "<<d<<" threshold "<<M<<" maxstar "<<r<<" star classes "<<seeds.size()<<"\n";
 if(argc>7 && std::string(argv[7])=="emit"){
  for(int i=0;i<(int)seeds.size();i++){std::cout<<i;for(Mask x=seeds[i].first;x;)std::cout<<" +"<<take(x);for(Mask x=seeds[i].second;x;)std::cout<<" -"<<take(x);std::cout<<"\n";}return 0;
 }
 if(argc>7)faceMode=std::atoi(argv[7]);if(argc>8)faceLimit=std::atoi(argv[8]);if(faceMode)setupFaces();
 auto st=std::chrono::steady_clock::now();int done=0;
 for(int j=lo;j<(int)seeds.size()&&j<hi&&!answer&&nodes<budget;j++){
     U64 before=nodes;dfs({seeds[j].first,seeds[j].second});
     if(nodes<budget){done++;std::cout<<"row "<<j<<" nodes "<<nodes-before<<"\n";}
 }
 std::cout<<"done "<<done<<" nodes "<<nodes<<" degree "<<rejectDegree<<" face "<<rejectFace<<" card "<<rejectCard<<" cycle "<<rejectCycle<<" conn "<<rejectConn<<" ms "<<std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-st).count()<<" answer "<<(U64)(answer>>64)<<":"<<(U64)answer<<"\n";
}
