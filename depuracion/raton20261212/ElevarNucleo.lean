/- Elegir un representante por potencias de dos, con parámetro en 1 módulo 6. -/
import AlturaTerminal
import NucleoPositivo

namespace NucleoPositivo
open Salidas Copa

def Escala (r : Nat) := ∀ t, t%3≠0 → Junta t (3^r*t)
def Fila (r p : Nat) := ∀ n, n%6=1 → Junta (3^p*n+1) (3^r*(3^p*n+1))

theorem potencia (k : Nat) : ∃ d, d%3=2 ∧ 2^(4*3^k)=1+3^(k+1)*d := by
  obtain ⟨a,ha⟩ := Altura.vuelta k
  refine ⟨5*(3*a+1),by omega,?_⟩
  rw [Nat.pow_mul,show 2^4=16 by decide,ha,Nat.pow_succ]
  grind

theorem avanzar (k w i t d : Nat) (ht : 2^i*w=3^(k+1)*t+1)
    (hd : 2^(4*3^k)=1+3^(k+1)*d) :
    2^(4*3^k+i)*w=3^(k+1)*(t+d*(2^i*w))+1 := by
  rw [Nat.pow_add,Nat.mul_assoc,hd,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc (3^(k+1)),Nat.mul_add (3^(k+1)),ht]
  omega

theorem elegir (k w i t b : Nat) (hi : 0<i) (ht : 2^i*w=3^(k+1)*t+1)
    (hb : b≤1) : ∃ j n, 0<j ∧ 2^j*w=3^(k+1)*n+1 ∧ n%3=b := by
  obtain ⟨d,hd,he⟩ := potencia k
  have h1 := avanzar k w i t d ht he
  have h2 := avanzar k w _ _ d h1 he
  have suma (v s : Nat) (h : v=3^(k+1)*s+1) : d*v%3=2 := by
    rw [Nat.mul_mod,hd,h,Nat.pow_succ',Nat.mul_assoc,
      show (3*(3^k*s)+1)%3=1 by omega]
  have h3 := suma _ _ ht
  have h4 := suma _ _ h1
  by_cases hu : t%3=b
  · exact ⟨i,t,hi,ht,hu⟩
  by_cases hv : (t+d*(2^i*w))%3=b
  · exact ⟨_,_,by omega,h1,hv⟩
  exact ⟨_,_,by omega,h2,by omega⟩

theorem alcanzar (k w : Nat) (hw : w%3≠0) :
    ∃ i t, 0<i ∧ 2^i*w=3^(k+1)*t+1 := by
  induction k with
  | zero =>
    by_cases h : w%3=1
    · exact ⟨2,(4*w-1)/3,by decide,by omega⟩
    · exact ⟨1,(2*w-1)/3,by decide,by omega⟩
  | succ k ih =>
    obtain ⟨i,t,hi,ht⟩ := ih
    obtain ⟨j,n,hj,hn,hr⟩ := elegir k w i t 0 hi ht (by decide)
    refine ⟨j,n/3,hj,?_⟩
    rw [hn,Nat.pow_succ _ (k+1),Nat.mul_assoc,show 3*(n/3)=n by omega]

theorem representante (p w : Nat) (hp : 1≤p) (hw : w%3≠0) :
    ∃ i n, 0<i ∧ n%6=1 ∧ 2^i*w=3^p*n+1 := by
  cases p with
  | zero => omega
  | succ k =>
    obtain ⟨i,t,hi,ht⟩ := alcanzar k w hw
    obtain ⟨j,n,hj,hn,hr⟩ := elegir k w i t 1 hi ht (by decide)
    have he : 2^j*w%2=0 := by
      cases j with
      | zero => omega
      | succ j => rw [Nat.pow_succ',Nat.mul_assoc]; omega
    rw [hn] at he
    have hg : 3^(k+1)*n%2=n%2 := by rw [Nat.mul_mod,Nat.pow_mod]; simp
    exact ⟨j,n,hj,by omega,hn⟩

theorem reducir_fila {r p : Nat} (hp : 1≤p) : Escala r ↔ Fila r p := by
  constructor
  · intro h n _
    apply h
    cases p with
    | zero => omega
    | succ k => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  intro h w hw
  obtain ⟨i,n,_,hn,he⟩ := representante p w hp hw
  have hj := h n hn
  rw [←he,Nat.mul_left_comm (3^r)] at hj
  exact TresUnos.trans (show Junta w (2^i*w) from ⟨0,i,(dobles i w).symm⟩)
    (TresUnos.trans hj (show Junta (2^i*(3^r*w)) (3^r*w) from ⟨i,0,dobles i _⟩))

#print axioms representante
#print axioms reducir_fila
end NucleoPositivo
