import DosSitiosSeis
import BandaImpar
import IntervaloImpar

/-! Una progresión para cada fecha desde 45. Las fechas de los dos
orígenes pueden crecer juntas sin alterar la fórmula del socio. -/
namespace RelojSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase
open DosSitiosSeis BandaImpar
set_option maxHeartbeats 14000000

def P (k : Nat) := 1825774398+5435817984*k
def M (k : Nat) := 756331146877951+2^51*k
def Z (k : Nat) := 1867168932297745+3^33*k

variable {l k z q u j m a : Nat}

theorem semilla (k : Nat) :
    0<M k ∧ M k<n (P k) ∧ 729*M k+1241=512*n (P k) ∧
    iterar 42 (n (P k))=3*Z k+2 ∧ peso 42 (n (P k))=28 ∧
    iterar 51 (M k)=Z k ∧ peso 51 (M k)=33 := by
  have r := Reinicios.alzar 42 1076885558738335 (729*k)
  have s := Reinicios.alzar 51 756331146877951 k
  rw [show iterar 42 1076885558738335=5601506796893237 by decide +kernel,
      show peso 42 1076885558738335=28 by decide +kernel] at r
  rw [show iterar 51 756331146877951=1867168932297745 by decide +kernel,
      show peso 51 756331146877951=33 by decide +kernel] at s
  rw [show n (P k)=1076885558738335+2^42*(729*k) by unfold n P; omega]
  unfold M Z
  omega

theorem base (k : Nat) :
    RachaInversa.N centro k=n (P k) ∧ RachaInversa.N izquierdo k=n (P k) ∧
    RachaInversa.Y centro k=3*Z k+2 ∧ RachaInversa.Y izquierdo k=Z k := by
  simp [RachaInversa.N,RachaInversa.Y,centro,izquierdo,n,P,Z]
  omega

def Costo (a x v : Nat) := ∀ m j, m<a → iterar j m=x → v<peso j m

theorem dos (e : Todo l (Z k) z) :
    Costo (n (P k)) (3*z+2) (34+l) ∧ Costo (n (P k)) z (32+l) := by
  obtain ⟨na,nb,ya,yb⟩ := base k
  constructor
  · intro m j mn eq
    apply RachaInversa.sin_visita datos.1 principal (k:=k) (l:=l) _ _ eq
    · rw [ya]
      exact derecha e
    rwa [na]
  intro m j mn eq
  apply RachaInversa.sin_visita datos.2 otro (k:=k) (l:=l) _ _ eq
  · rw [yb]
    exact e
  rwa [nb]

theorem grande (e : Todo l (Z k) z) (p : 1≤l) :
    2*n (P k)≤z ∧ z%3=2 := by
  obtain ⟨i,rfl⟩ : ∃ i, l=i+1 := ⟨l-1,by omega⟩
  unfold Todo at e
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ,Nat.mul_assoc] at e
  have d : 3*(Z k+1)≤2*(z+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=i))
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  refine ⟨by unfold n P; unfold Z at d; omega,?_⟩
  have c : (2^i*(2*(z+1)))%3=0 := by
    rw [e,Nat.mul_left_comm (3^i) 3]
    omega
  have u := RachaInversa.tres c
  omega

theorem medio (alto : a≤u) (modulo : u%3=1) (c : Costo a (2*u) z) : Costo a u z := by
  intro m j mn e
  cases j with
  | zero => rw [iterar] at e; omega
  | succ j =>
    rw [ultimo,T] at e
    rw [peso_ultimo]
    split at e
    · have b := c m j mn (by omega)
      omega
    omega

theorem cuatro (e : Todo l (Z k) (4*q+2)) (p : 1≤l) :
    Costo (n (P k)) (6*q+4) (34+l) ∧ Costo (n (P k)) (3*q+2) (33+l) := by
  obtain ⟨g,r⟩ := grande e p
  obtain ⟨x,z⟩ := dos e
  rw [show 3*(4*q+2)+2=2*(6*q+4) by omega] at x
  rw [show 4*q+2=2*(2*q+1) by omega] at z
  have a := medio (by omega) (by omega) x
  have b := medio (by omega) (by omega) z
  refine ⟨a,?_⟩
  intro m j mn eq
  cases j with
  | zero => rw [iterar] at eq; omega
  | succ j =>
    rw [ultimo,T] at eq
    rw [peso_ultimo]
    split at eq
    · have v := a m j mn (by omega)
      omega
    have v := b m j mn (by omega)
    omega

theorem ambos (e : Todo l (Z k) (4*q+2)) :
    iterar (43+l) (n (P k))=6*q+4 ∧ peso (43+l) (n (P k))=28+l ∧
    iterar (44+l) (n (P k))=3*q+2 ∧ peso (44+l) (n (P k))=28+l ∧
    iterar (53+l) (M k)=3*q+2 ∧ peso (53+l) (M k)=34+l := by
  obtain ⟨_,_,_,sx,wx,sz,wz⟩ := semilla k
  have h : T (3*(4*q+2)+2)=6*q+4 := by unfold T; split <;> omega
  have a : T (6*q+4)=3*q+2 := by unfold T; split <;> omega
  have b : T (4*q+2)=2*q+1 := by unfold T; split <;> omega
  have c : T (2*q+1)=3*q+2 := by unfold T; split <;> omega
  have ix := sigue (derecha e)
  have iz := sigue e
  have l1 : iterar (43+l) (n (P k))=6*q+4 ∧ peso (43+l) (n (P k))=28+l := by
    rw [show 43+l=42+l+1 by omega,ultimo,peso_ultimo,sumar,junta,sx,wx,ix.1,ix.2,h]
    omega
  refine ⟨l1.1,l1.2,?_⟩
  rw [show 44+l=43+l+1 by omega,ultimo,peso_ultimo,l1.1,l1.2,a,
      show 53+l=51+l+1+1 by omega,ultimo,peso_ultimo,ultimo,peso_ultimo,
      sumar,junta,sz,wz,iz.1,iz.2,b,c]
  omega

end RelojSeis

namespace RelojSeis
open Salidas Reinicios FechaImpar CuatroImpares IdentidadBase
open BandaImpar

def Aporte (h k : Nat) :=
  (∀ i, i<h → ¬ Llega (n (P k)) i 6) ∧ ¬ Llega (n (P k)) h 5 ∧
  Llega (n (P k)) h 6 ∧
  0<M k ∧ M k<n (P k) ∧ 729*M k+1241=512*n (P k) ∧
  iterar (h+9) (M k)=iterar h (n (P k)) ∧
  peso (h+9) (M k)=peso h (n (P k))+6

theorem primero {k l z : Nat} (e : Todo l (Z k) z)
    (modulo : z%4=2) (pos : 1≤l) : Aporte (44+l) k := by
  obtain ⟨q,rfl⟩ : ∃ q, z=4*q+2 := ⟨z/4,by omega⟩
  obtain ⟨iz,fin⟩ := cuatro e pos
  obtain ⟨a,b,c,d,s,t⟩ := ambos e
  obtain ⟨p,mn,lin,_⟩ := semilla k
  refine ⟨?_,?_,⟨_,53+l,p,mn,s.trans c.symm,by omega⟩,p,mn,lin,?_,?_⟩
  · rintro i li ⟨v,j,_,v1,eq,pe⟩
    obtain ⟨j',dj,wj⟩ := IntervaloImpar.prolongar eq (by omega : i≤43+l)
    have := iz v j' v1 (dj.trans a)
    omega
  · rintro ⟨v,j,_,v1,eq,pe⟩
    have := fin v j v1 (eq.trans c)
    omega
  · rw [show 44+l+9=53+l by omega,s,c]
  rw [show 44+l+9=53+l by omega,t,d]
  omega

theorem cada_fecha (h : Nat) (c : 45≤h) :
    ∃ k, k<2^(h-42) ∧ ∀ v, Aporte h (k+2^(h-42)*v) := by
  obtain ⟨k,b,ex⟩ := BandaImpar.salida 1867168932297745 (h-44)
  rw [show h-44+2=h-42 by omega] at b ex
  refine ⟨k,b,?_⟩
  intro v
  obtain ⟨z,e,m⟩ := ex v
  have a := primero (k:=k+2^(h-42)*v) e m (by omega)
  rwa [show 44+(h-44)=h by omega] at a

theorem todas_las_fechas (h : Nat) (c : 45≤h) :
    ∃ t, t<81*2^(h-16) ∧ ∀ v,
      let x := n (t+81*2^(h-16)*v)
      (∀ i, i<h → ¬ Llega x i 6) ∧ ¬ Llega x h 5 ∧
      ∃ m, 0<m ∧ m<x ∧ 729*m+1241=512*x ∧ iterar (h+9) m=iterar h x ∧
        peso (h+9) m=peso h x+6 := by
  obtain ⟨k,b,r⟩ := cada_fecha h c
  have eq : 81*2^(h-16)=5435817984*2^(h-42) := by
    rw [show h-16=26+(h-42) by omega,Nat.pow_add,← Nat.mul_assoc]
  refine ⟨P k,by rw [eq]; unfold P; omega,?_⟩
  intro v
  have e : P k+81*2^(h-16)*v=P (k+2^(h-42)*v) := by
    unfold P
    rw [eq,Nat.mul_add,Nat.mul_assoc 5435817984, Nat.add_assoc]
  rw [e]
  obtain ⟨f,g,_,z⟩ := r v
  exact ⟨f,g,_,z⟩
end RelojSeis
#print axioms RelojSeis.primero
#print axioms RelojSeis.cada_fecha
#print axioms RelojSeis.todas_las_fechas
