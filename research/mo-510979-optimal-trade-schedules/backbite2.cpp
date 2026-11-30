#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <utility>
#include <vector>
using namespace std;
using M=pair<int,int>;
using W=vector<M>;
mt19937 gen; int n,goal; int rnd(int m){return gen()%m;}
void dual(W &w){int p[64];iota(p,p+n,0);for(auto &[i,j]:w){auto a=p[i],b=p[j];swap(p[i],p[j]);i=a;j=b;}}
struct State {
 int p[64], row[64], col[64];uint64_t s[64];
 State(){iota(p,p+n,0);for(int i=0;i<n;i++){s[i]=1ULL<<i;row[i]=col[i]=n-1;}}
 bool fresh(int i,int j){return !(s[i]>>p[j]&1)&&!(s[j]>>p[i]&1);}
 void take(int i,int j){
   swap(p[i],p[j]);s[i]|=1ULL<<p[i];s[j]|=1ULL<<p[j];row[i]--;row[j]--;col[p[i]]--;col[p[j]]--;
 }
};
void trim(W &w,int count){
 for (int k=0;k<count&&w.size();k++){
  uint64_t mask=0;int pos=-1,tot=0;
  for(int t=w.size()-1;t>=0;t--){auto [a,b]=w[t];uint64_t e=1ULL<<a|1ULL<<b;
    if(!(mask&e)&&rnd(++tot)==0)pos=t;
    mask|=e;if(popcount(mask)==n)break;
  }
  w.erase(w.begin()+pos);
 }
}
void extend(W &w){
 State st;for(auto [a,b]:w) st.take(a,b);
 const bool strict=rnd(10)!=0; 
 for(;;){
  int hi=-1000000; M best{-1,-1};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(st.fresh(i,j)){
   int bad=((st.row[i]==1)!=(st.col[st.p[j]]==1))+((st.row[j]==1)!=(st.col[st.p[i]]==1));
   if(bad&&strict)continue;
   int v=rnd(1000)-bad*2000;
   if(v>hi){hi=v;best={i,j};}
  }
  if(best.first<0)break;
  st.take(best.first,best.second);w.push_back(best);
 }
}
int main(int argc,char**argv){
 n=stoi(argv[1]);goal=n*(n-1)/2;gen.seed(stoul(argv[2]));double time=stod(argv[3]);string path=argv[4];
 W current, record,start;State st;
 for(int k=0;k<goal;k++){int i=2*k%n,j=(i+1)%n;if(!st.fresh(i,j))break;st.take(i,j);start.emplace_back(i,j);}
 record=start;current=start;
 if(argc>5){ifstream f(argv[5]); int N,def,a,b;f>>N>>def; W load;while(f>>a>>b)load.emplace_back(a,b);if(N==n&&load.size()>0){record=load;current=load;}}
 vector<W> reservoir={record}; int iter=0;
 auto begin=chrono::steady_clock::now();
 for(;chrono::duration<double>(chrono::steady_clock::now()-begin).count()<time;iter++){
  W q=current;if(rnd(250)==0)q=reservoir[rnd(reservoir.size())];
  if(rnd(2))reverse(q.begin(),q.end());if(rnd(2))dual(q);
  int trimcount=1;while(rnd(3)!=0)trimcount++;if(rnd(100)==0)trimcount+=rnd(n);
  trim(q,trimcount);if(rnd(4)==0)reverse(q.begin(),q.end());extend(q);
  if(q.size()>record.size()){record=q;reservoir={q};cerr<<"best "<<record.size()<<" / "<<goal<<" at "<<iter<<"\n";
   ofstream out(path);out<<n<<" "<<goal-q.size()<<"\n";for(auto [a,b]:q)out<<a<<" "<<b<<"\n";out.close();
   if(q.size()==goal)return 0;
  }
  if(q.size()==record.size() && rnd(5)==0){if(reservoir.size()<40)reservoir.push_back(q);else reservoir[rnd(reservoir.size())]=q;}
  int diff=int(current.size())-int(q.size());if(diff<=0|| (diff<5&&rnd(1<<(2*diff))==0))current=move(q);
 }
 cerr<<"done "<<iter<<" best "<<record.size()<<"\n";
}
