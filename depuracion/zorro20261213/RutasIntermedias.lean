/- Gatas y Ratón. Certificados finitos sobre pendientes estrictas.
   Se comprueban los dos extremos racionales de cada intervalo. -/
import VisitaIntermedia
namespace Franjas.Intermedias
open Una
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def estado : Nat → Nat × Nat × Nat
  | 0 => (0,11,47)
  | 1 => (1,3,10)
  | 2 => (1,9,71)
  | 3 => (1,2,20)
  | 4 => (1,2,47)
  | 5 => (0,8,76)
  | _ => (2,4,26)

def factor (k : Nat) := if k=2 ∨ k=6 then 3 else 1

def arcos : List (Nat × Nat × String) := [
  (0,0,"11011100"),
  (0,1,"10111010"),
  (0,2,"10111011"),
  (1,0,"11011100"),
  (2,1,"10011010"),
  (2,2,"10011011"),
  (0,0,"10111011100"),
  (0,1,"10110111010"),
  (0,2,"10110111011"),
  (2,0,"10011011100"),
  (2,1,"10010111010"),
  (2,2,"10010111011"),
  (0,5,"10110110"),
  (2,5,"10010110"),
  (5,4,"11011100"),
  (0,5,"10110110110"),
  (2,5,"10010110110"),
  (3,3,"10111100"),
  (4,3,"10111100"),
  (3,6,"10110111"),
  (4,6,"10110111"),
  (6,3,"10011100"),
  (6,6,"10010111"),
  (3,3,"10110111100"),
  (4,3,"10110111100"),
  (3,6,"10110110111"),
  (4,6,"10110110111"),
  (6,3,"10010111100"),
  (6,6,"10010110111")]

def cierres : List (Nat × Nat × Nat × Nat × Nat × Nat × String) := [
  (0,15,32768,19683,27,16,"10110110110110011101101101101101001101"),
  (0,18,3,2,146028888064,94143178827,"10110110110110110011101101101101101001101"),
  (0,16,35184372088832,22876792454961,37383395344384,22876792454961,"1011011011011100101101101101101101101101101001101"),
  (0,16,9007199254740992,5559060566555523,32768,19683,"101101101101110010110110110111100101101101101101101001101"),
  (3,26,67108864,43046721,71303168,43046721,"101101101101101101101101001101"),
  (3,34,17179869184,10460353203,27,16,"10110110111100101101101101101101001101"),
  (3,37,3,2,146028888064,94143178827,"10110110110111100101101101101101101001101"),
  (3,45,35184372088832,22876792454961,37383395344384,22876792454961,"1011011011011011011101100101101101101101101001101")]

def bits (s : String) := s.toList.map (fun a => if a='0' then 0 else 1)

-- Cada inversa de hasta k pasos tiene ganancia ≤ u/v.
def segura : Nat → Nat → Nat → Nat → Bool
  | 0,_,u,v => v≤u
  | k+1,t,u,v => v≤u && segura k (2*t) (2*u) v &&
      (t%3!=2 || segura k ((2*t-1)/3) (2*u) (3*v))

-- reloj=0 tras la visita de uno. Si objetivo<7 hay que acabar
-- en su terna y si objetivo=7 hay que cerrar la fusión.
def recorre (objetivo : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [],z,c,t,_,_,_,_,_ =>
      if objetivo=7 then z==1 && c==0 else (z,c,t)==estado objetivo
  | a::p,z,c,t,l,b,h,d,reloj =>
      let i := indice z c a
      let r := distancia z c a
      let s := resto81 t a
      let u := 3^a*l
      let v := 3^a*h
      let vis := p.isEmpty && (objetivo==0 || objetivo==3 || objetivo==4)
      !fuera z c a && i≤4 && (r>0 || (p.isEmpty && objetivo==7)) &&
        2*b≤u && (if i==0 then 6 else 2)*v≤17*(2*d) &&
        (if vis then s%27==20 && 3*b≤u && 16*v≤27*(2*d)
         else if reloj==1 then s%3==2 && v≤3*d
         else if reloj==0 then true else segura 4 s u (2*b)) &&
        recorre objetivo p i r s u (2*b) v (2*d) (reloj-1)

def arco (f : Nat × Nat × String) : Bool :=
  let (i,j,s) := f
  let (z,c,t) := estado i
  let p := bits s
  let l := if p.length=8 then 2048 else 1944
  let h := if p.length=11 then 2048 else if i=4 then 51*1296/32
           else if j=4 then 136*16 else 2187
  (p.length==8 || p.length==11) &&
    3^p.sum*factor i == 3^(if p.length=8 then 5 else 7)*factor j &&
    recorre j p z c t (l*factor i) 1296 (h*factor i) 1296 12

def cola (f : Nat × Nat × Nat × Nat × Nat × Nat × String) : Bool :=
  let (i,k,l,b,h,d,s) := f
  let (z,c,t) := estado i
  let p := bits s
  0<k && k≤p.length && p.length≤57 && 0<b && 0<d && l*d<h*b &&
    recorre 7 p z c t l b h d k

theorem tramos : arcos.length=29 ∧ arcos.all arco := by decide +kernel
theorem finales : cierres.length=8 ∧ cierres.all cola := by decide +kernel

#print axioms tramos
#print axioms finales
end Franjas.Intermedias
