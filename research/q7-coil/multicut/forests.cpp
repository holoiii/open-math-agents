#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <cstdio>
#include <cstdlib>
using U=uint64_t;
struct Row {U mask; unsigned pairing;};
struct Census {
 int d,N,k,goal; U all,D,nb[64]{}, ports[10]{};
 int index[64]{},low=0,high=0; unsigned long long calls=0, forests=0, compares=0; std::vector<Row> rs[65]; long cap;
 int vno(U x){return std::countr_zero(x);}
 int cnt(U x){return std::popcount(x);}
 Census(int d_,int k_,int g,long c):d(d_),N(1<<d),k(k_),goal(g),all(N==64?~0ULL:(U(1)<<N)-1),cap(c){
  for(int i=0;i<N;i++)for(int j=0;j<d;j++)nb[i]|=U(1)<<(i^(1<<j));
 }
 void record(U chosen,unsigned pm){
  ++forests;int size=cnt(chosen);
  high=std::max(size,high);
  if(size>=low)rs[size].push_back({chosen&~D,pm});
 }
 void first(U remaining, U chosen,U blocked,unsigned pm){
  if(!remaining){record(chosen,pm);return;}
  int a=vno(remaining);U bit=U(1)<<a;
  walk(a,a,remaining^bit,chosen|bit,blocked,pm);
 }
 void walk(int a,int v,U other,U chosen,U blocked,unsigned pm){
  ++calls;if(cap && (long)calls>=cap)return;
  // A future component may not use any neighbor of this vertex once its
  // successor has been selected. The current endpoint can close immediately.
  U fr=nb[v]&~blocked&~chosen;
  U near=fr&other;
  if(v!=a && near){
    if(near&(near-1))return;
    int b=vno(near);first(other^near,chosen|near,blocked|nb[v]|nb[b],pm | (index[b]<<(3*index[a])) | (index[a]<<(3*index[b])));return;
  }
  fr&=~D;
  while(fr){
    U wbit=fr&-fr;fr^=wbit;int w=vno(wbit);
    // No new interior vertex may be joined to a completed/saturated endpoint.
    // Current unused endpoints are tested when entering its next recursion.
    walk(a,w,other,chosen|wbit,blocked|nb[v],pm);
  }
 }
 int joined(unsigned a,unsigned b){
  int cur=0,steps=0;do {cur=(a>>(3*cur))&7;cur=(b>>(3*cur))&7;steps+=2;}while(cur!=0 && steps<=k);return steps==k;
 }
 void go(U mask,int cutoff){
  D=mask;low=cutoff;high=0;calls=forests=compares=0;
  int i=0;for(U w=D;w;w&=w-1)index[vno(w)]=i++;
  if(i!=k)abort();
  for(auto&v:rs)v.clear();
  first(D,0,0,0);
 }
 int match(){
   int ans=0;
   for(int n=high;n>0;n--)for(auto a:rs[n])for(int m=std::max(goal-n,low);m<=n;m++)for(auto b:rs[m]){
    ++compares;if((a.mask&b.mask)==0 && joined(a.pairing,b.pairing))return n+m;
   }
   return ans;
 }
};
int main(int ac,char**av){
 if(ac!=7)return 2;int d=atoi(av[1]),k=atoi(av[2]),goal=atoi(av[3]),cutoff=atoi(av[4]),nr=atoi(av[5]);long cap=atol(av[6]);if(k>8 || d>6)return 2;
 Census z(d,k,goal,cap);U D;int a,b,g=0;long long nodes=0,rows=0,ret=0;
 while(g<nr && scanf("%llx%d%d",(unsigned long long*)&D,&a,&b)==3){
  auto now=std::chrono::steady_clock::now();z.go(D,cutoff);int n=z.match();long count=0;for(auto&v:z.rs)count+=v.size();
  printf("%d %016llx calls %llu all %llu retained %ld max %d yes %d pairs %llu ms %lld\n",g,(unsigned long long)D,z.calls,z.forests,count,z.high,n,z.compares,(long long)std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-now).count());fflush(stdout);
  nodes+=z.calls;rows+=z.forests;ret+=count;g++;
 }
 fprintf(stderr,"cases %d total nodes %lld forests %lld retained %lld\n",g,nodes,rows,ret);
}
