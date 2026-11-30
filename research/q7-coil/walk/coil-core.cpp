#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
using U=uint64_t;
using Clock=std::chrono::steady_clock;
const U ONE=1;
int dim=6, goal=28, lim=0, seed=3, width=9, boundDepth=8, strategy=7;
U quota=0, all, hood[64], evenOrd, nodes=0, byDepth[100]={}, bounds[8]={}, cycles[100]={};
int moves[128], verts[128], dirs[7], best=0;
unsigned canon0; bool stop=false; int maxSuffix=0;
unsigned char cap[65536], cap2e[65536], cap2o[65536], capstrong[65536];
U bands[8][8]={};
U pop(U x){return std::popcount(x);}
unsigned signature(int start,int increment,int len){
 unsigned rank[7]={},word=0,high=0; for(int j=0;j<len;j++){
  unsigned d=moves[start+j*increment]; if(!rank[d])rank[d]=++high;word=(word<<3)|(rank[d]-1);
 }
 return word;
}
unsigned canonicalSuffix(int end,int inc,int len){
 unsigned seen=0;int at=inc==-1?end:end-len+1;
 for(int j=0;j<seed;j++){int i=moves[at+j*inc]; if((seen>>i)&1)return 0; seen|=1<<i;}
 return signature(at,inc,len);
}
bool forest16(unsigned mask){
 unsigned visited=0;
 for(unsigned i=0;i<16;i++)if(mask>>i&1){
  unsigned nb=((1u<<(i^8))|(1u<<(i^9))|(1u<<(i^10))|(1u<<(i^12)))&mask;
  if(std::popcount(nb)>2)return false;
  if(visited>>i&1)continue;
  unsigned todo=1u<<i,comp=0,t=0;while(todo){unsigned x=std::countr_zero(todo);todo&=todo-1;
   if((comp>>x)&1)continue; comp|=1u<<x;
   unsigned hood=((1u<<(x^8))|(1u<<(x^9))|(1u<<(x^10))|(1u<<(x^12)))&mask;
   t+=std::popcount(hood);todo|=hood&~comp;
  }
  if(t>=2*std::popcount(comp))return false;visited|=comp;
 }return true;
}
void build(){
 for(unsigned m=1;m<65536;m++){
  if(forest16(m)){unsigned a=std::popcount(m&255),b=std::popcount(m>>8); cap[m]=a+b;cap2e[m]=2*a+b;cap2o[m]=a+2*b;}
  else for(unsigned t=m;t;t&=t-1){unsigned r=m^(t&-t);
   cap[m]=std::max(cap[m],cap[r]);cap2e[m]=std::max(cap2e[m],cap2e[r]);cap2o[m]=std::max(cap2o[m],cap2o[r]);}
 }
 all=dim==7?~U(0):(ONE<<(1<<(dim-1)))-1;
 for(int i=0;i<dim;i++)dirs[i]=i?1<<(i-1):0;
 for(int v=0;v<(1<<(dim-1));v++)for(int i=0;i<dim;i++)hood[v]|=ONE<<(v^dirs[i]);
 for(int i=0;i<dim-1;i++)for(int v=0;v<(1<<(dim-1));v++)if(!(v&(1<<i)))bands[0][i]|=ONE<<v;
}
U nbr(U s){
 U h=s;for(int i=0;i<dim-1;i++){U mask=bands[0][i];int k=1<<i; h|=((s&mask)<<k)|((s>>k)&mask);}return h;
}
bool lost(U a,U b,int needE,int needO){
 U closers=b&hood[0];
 if(!closers)return true;
 return (int)pop(a)<needE || (int)pop(b&~closers)+1<needO;
}
bool bound(int v,int d,U a,U b){
 int needE=goal/2-(d/2+1),needO=goal/2-(d+1)/2;
 if(lost(a,b,needE,needO)){bounds[0]++;return true;}
 if(d<boundDepth)return false;
 if(strategy&1){
  U c=b&hood[0],cc=0;
  for(U m=c;m;m&=m-1){int k=std::countr_zero(m); if((hood[k]&a)||(!(d%2)&&d+2>=goal&&(hood[k]&(ONE<<v))))cc|=ONE<<k;}
  if(!cc){bounds[1]++;return true;}
  b=(b&~c)|cc;
 }
 if(strategy&8){
  U current=ONE<<v;
  for(int r=0;r<3;r++){
   U z=b&~hood[0],closers=b&hood[0],currentE=(!(d&1))?current:0,currentO=(d&1)?current:0;
   U e=a|currentE,o=z|currentO;
   U seenE=e,seenO=o,twoE=0,twoO=0;
   for(int j=0;j<dim-1;j++){U mask=bands[0][j];int k=1<<j;
    U ee=((e&mask)<<k)|((e>>k)&mask);
    U oo=((o&mask)<<k)|((o>>k)&mask);
    twoE|=ee&seenE;twoO|=oo&seenO;seenE|=ee;seenO|=oo;
   }
   U aa=a&(twoO|(seenO&nbr(closers)));
   U bb=(z&twoE)|(closers&seenE);
   if(aa==a&&bb==b)break;
   a=aa;b=bb;
   if(lost(a,b,needE,needO)){bounds[5]++;return true;}
  }
 }
 if(strategy&2){
  U ca=0,cb=0,pa=0,pb=0;
  if(d%2)pa=hood[v]&a; else pb=hood[v]&b;
  while(pa||pb){ca|=pa;cb|=pb;U ta=nbr(pb&~hood[0])&a&~ca;pb=nbr(pa)&b&~cb;pa=ta;}
  a=ca;b=cb;
  if(lost(a,b,needE,needO)){bounds[2]++;return true;}
 }
 if(strategy&4){
  int S=0,T=0,V=0;
  for(int i=0;i<(1<<(dim-1));i+=8){
   unsigned k=((a>>i)&255)|(((b>>i)&255)<<8);S+=cap[k];T+=cap2e[k];V+=cap2o[k];}
  if(S<needE+needO||T<2*needE+needO||V<needE+2*needO){bounds[3]++;return true;}
 }
 return false;
}
void dfs(int v,int d,int maxdir,U A,U B){
 if(stop)return;
 if(quota&&nodes>=quota){stop=true;return;}
 nodes++;byDepth[d]++;
 if((nodes&((U(1)<<29)-1))==0){fprintf(stderr,"progress %lu prefix ",nodes);for(int i=0;i<std::min(11,d);i++)fprintf(stderr,"%d",moves[i]);fputc(10,stderr);fflush(stderr);}
 if(lim&&d>=lim)return;
 U ae=(~A)&all,ao=(~B)&all;
 if(d%2)ao&=~(ONE<<v);else ae&=~(ONE<<v);
 if(bound(v,d,ae,ao))return;
 int top=std::min(maxdir+1,dim-1);
 U Anew=A,Bnew=B;
 if(d%2){Anew|=hood[v];Bnew|=ONE<<v;}else{Bnew|=hood[v];Anew|=ONE<<v;}
 for(int dir=0;dir<=top;dir++){
  int w=v^dirs[dir]; U bit=ONE<<w;
  if((d%2?A:B)&bit)continue;
  moves[d]=dir;verts[d+1]=w;
  if(width&&d+1>=width){
   if(d+1==width)canon0=signature(0,1,width);
   if(canonicalSuffix(d,1,width)>canon0||canonicalSuffix(d,-1,width)>canon0){bounds[4]++;continue;}
  }
  if(d%2==0&&(hood[0]&bit)){
   if(d+2>=goal){cycles[d+2]++;if(d+2>best){best=d+2;printf("witness %d ",best);
    for(int j=0;j<=d;j++)printf("%d",moves[j]);
    for(int j=0;j<dim;j++)if(dirs[j]==w)printf("%d\n",j);fflush(stdout);}}
  } else dfs(w,d+1,std::max(maxdir,dir),Anew,Bnew);
 }
}
int main(int argc,char**argv){
 dim=argc>1?atoi(argv[1]):6; goal=argc>2?atoi(argv[2]):28;seed=argc>3?atoi(argv[3]):3;
 width=argc>4?atoi(argv[4]):8;strategy=argc>5?atoi(argv[5]):7;boundDepth=argc>6?atoi(argv[6]):8;
 quota=argc>7?strtoull(argv[7],0,10):0;lim=argc>8?atoi(argv[8]):0;
 build();int v=0,maxdir=-1;U A=1,B=0;
 std::string forced=argc>9?argv[9]:"";if(forced.empty())for(int j=0;j<seed;j++)forced.push_back('0'+j);
 for(int d=0;d<(int)forced.size();d++){int j=forced[d]-'0';int w=v^dirs[j];U bit=ONE<<w;
  if(j>maxdir+1||(d%2?A:B)&bit){puts("illegal forced prefix");return 2;}
  if(d==0)A|=1;else if(d%2){A|=hood[v]; B|=ONE<<v;}else{B|=hood[v];A|=ONE<<v;}
  moves[d]=j;v=w;verts[d+1]=w;maxdir=std::max(maxdir,j);
 }
 if(width&&forced.size()>=unsigned(width))canon0=signature(0,1,width);
 auto start=Clock::now();dfs(v,forced.size(),maxdir,A,B);
 printf("Q%d goal%d prefix%s canon%d strategy%d cut%d nodecap%lu nodes %lu completed %s seconds %.3f best %d cuts",dim,goal,forced.c_str(),width,strategy,boundDepth,quota,nodes,stop?"NO":"yes",std::chrono::duration<double>(Clock::now()-start).count(),best);
 for(U n:bounds)printf(" %lu",n);puts("");
 for(int d=0;d<100;d++)if(byDepth[d])printf("%d %lu\n",d,byDepth[d]);
}
