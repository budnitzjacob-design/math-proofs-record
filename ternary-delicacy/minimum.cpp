#include <cstdint>
#include <iostream>
#include <string>
using Bits = unsigned __int128;
bool append_ok(Bits word,int n) {
    for(int p=1;2*p<=n;++p)
        if (((word^(word>>(2*p))) & ((Bits(1)<<(2*p))-1))==0) return false;
    return true;
}
std::string source="01",witness;
unsigned long long visited=0;
bool rival(Bits prefix,int pos,int left,bool changed) {
    if(pos==int(source.size())) return changed;
    int c=source[pos]-'0';
    for(int k=0;k<(left?3:1);++k){
        Bits next=(prefix<<2)|((c+k)%3);
        if(append_ok(next,pos+1) && rival(next,pos+1,left-(k!=0),changed||k!=0)) return true;
    }
    return false;
}
void search(Bits w,int cap) {
    int n=source.size();
    {
        ++visited;
        if(!rival(0,0,4,false)){witness=source;return;}
    }
    if(n==cap) return;
    for(int c=0;c<3 && witness.empty();++c){
        Bits next=(w<<2)|c;
        if(append_ok(next,n+1)){source.push_back('0'+c);search(next,cap);source.pop_back();}
    }
}
int main(int argc,char** argv){int cap=argc==2?std::stoi(argv[1]):41;if(cap<31||cap>63)return 2;search(1,cap);std::cout<<"{\"summary\":\"Ternary radius-four search stop on witness\",\"visited\":"<<visited<<",\"word\":\""<<witness<<"\"}\n";}
