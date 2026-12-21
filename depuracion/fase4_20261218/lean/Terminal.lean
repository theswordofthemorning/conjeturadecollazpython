import SaldoSigno

/-!
  Recuperar el signo en cada entero del parámetro. Se demuestra
  para toda la terminación, incluso antes de la cola de visitas.
-/
namespace TablaAlta
open Salidas TrasCorte Finset

variable {a b n y i k s e g : ℕ}

def ConSigno (k a b n y s i : ℕ) : Prop :=
  Buena k a b n y i ∧ ∀ j : ℕ, Signo (y+a*(i+2^k*j)) s

theorem marcaInicial (hx : y%3=1) (ha : a%3=0) (he : (y+a*e)%2=s) (t : ℕ) :
    Signo (y+a*(e+2*t)) s := by
  have hy : (y+a*(e+2*t))%3=1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hx]
  refine ⟨0,by omega,hy,?_⟩
  rw [iterar,show y+a*(e+2*t)=y+a*e+2*(a*t) by ring]
  omega

theorem hereda (hx : y%3=2) (h : Signo (T y) s) : Signo y s := by
  obtain ⟨l,hp,hr,hb⟩ := h
  refine ⟨l+1,?_,hr,hb⟩
  intro i hi
  cases i with
  | zero => exact hx
  | succ i => exact hp i (by omega)

theorem conservar (h : b<a) (he : e≤1) (hx : y%3=2) (ha : a%3=0)
    (hv : ∀ t : ℕ, T (y+a*(e+2*t))=T (y+a*e)+g*t)
    (hi : ConSigno k g (2*b) (n+b*e) (T (y+a*e)) s i) :
    ConSigno (k+1) a b n y s (e+2*i) := by
  refine ⟨traer h he hv hi.1,?_⟩
  intro j
  apply hereda
  · rw [Nat.add_mod,Nat.mul_mod,ha,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hx]
  rw [show e+2*i+2^(k+1)*j=e+2*(i+2^k*j) by rw [pow_succ]; ring,hv]
  exact hi.2 j

theorem cerrar (h : b<a) (he : e≤1) (hx : y%3=1) (ha : a%3=0)
    (hs : (y+a*e)%2=s)
    (hv : ∀ t : ℕ, T (y+a*(e+2*t))=T (y+a*e)+g*t)
    (hh : T (y+a*e)%3=resto true) (hg : g%3=0) (ho : g%2=1) (k n : ℕ) :
    ∃ S : Finset ℕ, S.card=visitas k g (2*b) true ∧
      ∀ i∈S, ConSigno (k+1) a b n y s i := by
  obtain ⟨S,hS,hc⟩ := todas k g (2*b) (n+b*e) _ _ hg ho (by omega) hh
  refine ⟨tramo e S,by rw [largo,hS],?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  refine ⟨traer h he hv (hc j hj),?_⟩
  intro l
  rw [show e+2*j+2^(k+1)*l=e+2*(j+2^k*l) by rw [pow_succ]; ring]
  exact marcaInicial hx ha hs _

theorem clases (k a b n y s : ℕ) (r : Bool) (h : valida a b s r)
    (ha : a%3=0) (ho : a%2=1) (hb : b%2=0) (hr : y%3=resto r) :
    ∃ S : Finset ℕ, S.card=elegidas k a b s r ∧ ∀ i∈S, ConSigno k a b n y s i := by
  induction k generalizing a b n y r with
  | zero => exact ⟨∅,by simp [elegidas],by simp⟩
  | succ k ih =>
    let e := y%2
    let f := 1-e
    have he : e≤1 := by unfold e;omega
    have hf : f≤1 := by unfold f;omega
    have hd : e≠f := by unfold f;omega
    have h0 : (y+a*e)%2=0 := by rw [Nat.add_mod,Nat.mul_mod,ho,one_mul];unfold e;omega
    have h1 : (y+a*f)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,ho,one_mul];unfold f e;omega
    obtain ⟨rt,p⟩ := hijoPar hr ha h0
    obtain ⟨ru,q⟩ := hijoImpar h1
    have hab := normal h
    cases r with
    | false =>
      rcases show s=0 ∨ s=1 by have := h.1;omega with rfl|rfl
      · exact cerrar hab he hr ha h0 p rt ha ho k n
      · exact cerrar hab hf hr ha h1 q ru (by omega) (by omega) k n
    | true =>
      obtain ⟨hs,hu⟩ := hijos h
      obtain ⟨S,hS,bs⟩ := ih a (2*b) (n+b*e) _ _ hs ha ho (by omega) rt
      obtain ⟨U,hU,bu⟩ := ih (3*a) (2*b) (n+b*f) _ _ hu (by omega) (by omega) (by omega) ru
      refine ⟨tramo e S ∪ tramo f U,by rw [juntos he hf hd,hS,hU,elegidas],?_⟩
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact conservar hab he hr ha p (bs j hj)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact conservar hab hf hr ha q (bu j hj)

#print axioms clases
end TablaAlta
