#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>

using u=uint64_t;
using M=unsigned __int128;
using Clock=std::chrono::steady_clock;
const M one=1;
int dim=7,goal=50,width=9,seed=5,opt=7,onset=9;
M all,evenBits,lower[7],hi[128];
int dirword[256],vertex[256],maxfound=0;
u calls=0,limit=0,stats[12]={},levels[129]={},solutions[129]={};
unsigned char cap[65536],capE[65536],capO[65536];
bool interrupted=false;
int mode=0;
unsigned rankTable[4096];
std::array<int,5> score(int tail){
 int n=128;M f=~one;int v=0,word[9]={0,1,2,3,4};
 for(int i=8;i>=5;i--){word[i]=tail&7;tail>>=3;}
 for(int i=0;i<9;i++){if(word[i]>=7)return {};
  int j=word[i],w=v^(1<<j);if(!(f&(one<<w)))return {};
  if(i)f&=~hi[v];f&=~(one<<w);v=w;
 }
 M a=(f&hi[0])&~hi[v],b=(f&hi[v])&~hi[0];
 auto pc=[](M x){return std::popcount((u)x)+std::popcount((u)(x>>64));};
 int aa=pc(a),bb=pc(b),free=pc(f),em=pc(f&evenBits),om=pc(f&~evenBits);
 if(mode==2)return {n-free,14-aa-bb,7-std::min(aa,bb),0,0};
 if(mode==3)return {14-aa-bb,n-free,7-std::min(aa,bb),0,0};
 if(mode==4)return {7-std::min(aa,bb),7-std::max(aa,bb),n-free,0,0};
 return {n-std::min(em,om),n-free,14-aa-bb,0,0};
}

int size(M x){return std::popcount((u)x)+std::popcount((u)(x>>64));}
int first(M x){return (u)x?std::countr_zero((u)x):64+std::countr_zero((u)(x>>64));}
M trans(M m,int j){int k=1<<j;return ((m&lower[j])<<k)|((m>>k)&lower[j]);}
M nbr(M m){M u=0;for(int j=0;j<dim;j++)u|=trans(m,j);return u;}
std::pair<M,M> oneTwo(M m){M one=0,two=0;for(int j=0;j<dim;j++){M e=trans(m,j);two|=one&e;one|=e;}return {one,two};}
bool isForest(unsigned m){
 unsigned seen=0;
 for(unsigned todo=m;todo;todo&=todo-1){
  auto i=std::countr_zero(todo);
  if(seen>>i&1)continue;
  unsigned work=1u<<i,comp=0,ds=0;
  while(work){auto x=std::countr_zero(work);work&=work-1;comp|=1<<x;
   unsigned ns=0;for(int d:{1,2,4,8})ns|=1u<<(x^d);ns&=m;
   int deg=std::popcount(ns);if(deg>2)return false;
   ds+=deg;work|=ns&~comp;
  }
  if(ds>=2*std::popcount(comp))return false;
  seen|=comp;
 }
 return true;
}
void setup(){
 int n=1<<dim; all=dim==7?~M(0):(one<<n)-1;
 for(int v=0;v<n;v++){
  if(!(std::popcount(unsigned(v))%2))evenBits|=one<<v;
  for(int j=0;j<dim;j++){hi[v]|=one<<(v^(1<<j));if(!(v&(1<<j)))lower[j]|=one<<v;}
 }
 for(unsigned m=1;m<65536;m++){
  if(isForest(m)){int E=std::popcount(m&0x9669),O=std::popcount(m&0x6996);
   cap[m]=E+O;capE[m]=2*E+O;capO[m]=2*O+E;
  }else for(unsigned t=m;t;t&=t-1){unsigned r=m^(t&-t);
   cap[m]=std::max(cap[m],cap[r]);capE[m]=std::max(capE[m],capE[r]);capO[m]=std::max(capO[m],capO[r]);
  }
 }
}
unsigned sig(int start,int inc,int len){
 unsigned names[7]={},maxname=0,word=0;
 for(int i=0;i<len;i++){int k=dirword[start+i*inc];if(!names[k])names[k]=++maxname;word=word*8+(names[k]-1);}
 if(!mode)return word;
 if((word>>12)!=668)return 0;
 if(mode==1)return 4096-(word&4095);
 return rankTable[word&4095];
}
void witness(int left,int right,int midpoint){
 int total=right-left+1+(midpoint>=0);
 solutions[total]++;
 if(total<=maxfound)return;maxfound=total;
 printf("witness %d ",total);
 for(int q=left;q<right;q++)printf("%d",dirword[q]);
 int s=vertex[left],t=vertex[right];
 if(midpoint>=0){printf("%d",std::countr_zero(unsigned(t^midpoint)));t=midpoint;}
 printf("%d\n",std::countr_zero(unsigned(t^s)));fflush(stdout);
}
bool fit(M f,M a,M b,int e,int o){
 if(!a||!b)return false;
 M h=f&~(a|b);
 int oe=bool(a&evenBits)+bool(b&evenBits);
 return size(h&evenBits)+oe>=e && size(h&~evenBits)+2-oe>=o;
}
bool shrink(int s,int t,int needE,int needO,M&f){
 M groups[2]={f&hi[s],f&hi[t]};
 if(!fit(f,groups[0],groups[1],needE,needO)){stats[0]++;return false;}
 if(opt&1)for(int round=0;round<3;round++){
  M a=groups[0],b=groups[1],in=(f&~(a|b))|(one<<s)|(one<<t);
  auto [onein,twoin]=oneTwo(in);
  M na=nbr(a),nb=nbr(b);
  M newf=f&(twoin|(onein&(na|nb))|(na&nb));
  if(newf==f)break;f=newf;groups[0]&=f;groups[1]&=f;
  if(!fit(f,groups[0],groups[1],needE,needO)){stats[1]++;return false;}
 }
 if(opt&2){
  M a=groups[0],b=groups[1],inner=f&~(a|b),seen=a,reach=a;
  while(reach){M n=nbr(reach)&inner&~seen;seen|=n;reach=n;}
  M closers=nbr(seen)&b;
  f=seen|closers;groups[1]=closers;
  if(!fit(f,groups[0],groups[1],needE,needO)){stats[2]++;return false;}
 }
 if(opt&4){
  int S=0,T=0,V=0;
  for(int j=0;j<(1<<dim);j+=16){
   int m=(unsigned)(f>>j)&65535;bool invert=std::popcount(unsigned(j))%2;
   S+=cap[m];T+=invert?capO[m]:capE[m];V+=invert?capE[m]:capO[m];
  }
  if(S<needE+needO||T<2*needE+needO||V<needE+2*needO){stats[3]++;return false;}
 }
 return true;
}
void search(int left,int right,int maxdir,M f,unsigned canon,bool hasCanon){
 if(interrupted)return;if(limit&&calls>=limit){interrupted=true;return;}calls++;
 int s=vertex[left],t=vertex[right],l=right-left+1;levels[l]++;
 if((calls&((u(1)<<28)-1))==0){fprintf(stderr,"progress %lu prefix ",calls);for(int i=64;i<std::min(74,right);i++)fprintf(stderr,"%d",dirword[i]);fputc(10,stderr);fflush(stderr);}
 if(hi[s]&(one<<t)){
  if(l>=goal)witness(left,right,-1);
  return;
 }
 M a=f&hi[s],b=f&hi[t],joint=a&b;
 if(joint&&l+1>=goal)witness(left,right,first(joint));
 f&=~joint;a&=f;b&=f;
 int usedE=l/2+((l%2)&&!(std::popcount(unsigned(s))%2));
 if(l>=onset){
  if(!shrink(s,t,goal/2-usedE,goal/2-(l-usedE),f))return;
  a&=f;b&=f;
 }
 if(!a||!b)return;
 bool takeLeft=hasCanon && (opt&8) && size(a)<size(b);
 int v=takeLeft?s:t,idx=takeLeft?left-1:right,ni=takeLeft?left-1:right+1;
 M opts=takeLeft?a:b;
 M next=f&~opts;
 for(int i=0;i<std::min(dim,maxdir+2);i++){
  int w=v^(1<<i);if(!(opts&(one<<w)))continue;
  vertex[ni]=w;dirword[idx]=i;
  int L=takeLeft?left-1:left,R=takeLeft?right:right+1;
  unsigned candidateCanon=canon;bool nc=hasCanon;
  if(!hasCanon && R-L>=width){candidateCanon=width?sig(L,1,width):0;nc=true;}
  if(nc&&width){
   int x=takeLeft?L:R-width;
   if(sig(x,1,width)>candidateCanon||sig(x+width-1,-1,width)>candidateCanon){stats[4]++;continue;}
  }
  search(L,R,std::max(maxdir,i),next,candidateCanon,nc);
 }
}
int main(int argc,char**argv){
 dim=argc>1?atoi(argv[1]):7;goal=argc>2?atoi(argv[2]):50;seed=argc>3?atoi(argv[3]):5;
 width=argc>4?atoi(argv[4]):9;opt=argc>5?atoi(argv[5]):15;onset=argc>6?atoi(argv[6]):8;
 limit=argc>7?strtoull(argv[7],nullptr,10):0;
 std::string word=argc>8?argv[8]:"";
 if(word.empty())for(int i=0;i<seed;i++)word.push_back('0'+i);
 mode=argc>9?atoi(argv[9]):0;
 if(mode && (dim!=7||width!=9||seed!=5))return 3;
 setup();
 if(mode>=2){
  std::array<int,4096> ids;std::array<std::array<int,5>,4096> scores;
  for(int i=0;i<4096;i++){ids[i]=i;scores[i]=score(i);}
  std::sort(ids.begin(),ids.end(),[&](int a,int b){return scores[a]==scores[b]?a<b:scores[a]<scores[b];});
  for(int i=0;i<4096;i++)rankTable[ids[i]]=i+1;
 }
 M f=all&~one;int v=0,maxdir=-1;vertex[64]=0;
 for(int i=0;i<(int)word.size();i++){int j=word[i]-'0',w=v^(1<<j);
  if(!(f&(one<<w))||j>maxdir+1){fprintf(stderr,"illegal prefix\n");return 2;}
  if(i)f&=~hi[v];f&=~(one<<w);
  dirword[64+i]=j;vertex[65+i]=v=w;maxdir=std::max(maxdir,j);
 }
 int right=64+word.size();auto begin=Clock::now();
 search(64,right,maxdir,f,width&&word.size()>=unsigned(width)?sig(64,1,width):0,word.size()>=unsigned(width));
 double sec=std::chrono::duration<double>(Clock::now()-begin).count();
 printf("Q%d bound%d seed%s width%d flags%d onset%d nodes%lu complete%s wall%.3f best%d cuts",dim,goal,word.c_str(),width,opt,onset,calls,interrupted?"NO":"yes",sec,maxfound);
 for(auto n:stats)printf(" %lu",n);puts("");
 for(int i=0;i<129;i++)if(levels[i])printf("%d %lu\n",i,levels[i]);
}
