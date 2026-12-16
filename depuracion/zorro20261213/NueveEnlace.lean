/- Una cadena con al menos nueve tramos debe estar en una de siete
   franjas y usar las diecisiete duraciones permitidas. -/
import DiecisieteEnlace
import CuatroEnlace
namespace NueveEnlace
open Salidas TresUnos FranjaEnlace EnlaceInterior DiecisieteEnlace

inductive Lista (h : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Prop
  | fin {k a e : Nat} (x : Lado k a e) (l : 2^h≤k) (u : k<2^(h+1)) :
      Lista h k a e k a e []
  | paso {k a e m b f t c g i : Nat} {L : List Nat}
      (x : Lado k a e) (s : m<k) (u : k<2^(h+1))
      (p : iterar i a=b) (d : 6*h/5+4≤i) (r : Lista h m b f t c g L) :
      Lista h k a e t c g (i::L)

theorem extremos {h k a e t c g : Nat} {L : List Nat}
    (r : Lista h k a e t c g L) :
    Lado k a e ∧ Lado t c g ∧ 2^h≤t ∧ t≤k ∧ k<2^(h+1) ∧
    (0<L.length → t<k) ∧ iterar L.sum a=c ∧ ∀ i ∈ L, 6*h/5+4≤i := by
  induction r with
  | fin x l u => exact ⟨x,x,l,by omega,u,by simp,rfl,by simp⟩
  | paso x s u p d _ ih =>
    obtain ⟨_,z,l,b,_,_,e,q⟩ := ih
    refine ⟨x,z,l,by omega,u,by omega,by rw [List.sum_cons,sumar,p,e],?_⟩
    simpa using And.intro d q

theorem pesos {h k a e t c g : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e t c g L) (u : L.sum≤400) :
    ∃ R, Suma L L.sum R ∧ peso L.sum a+e=R+g := by
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  induction r with
  | fin => exact ⟨0,.fin,by simp [peso]⟩
  | @paso k a e m b f t c g i L x s t1 p d r ih =>
    obtain ⟨y,_,a1,a2,_,_,_,_⟩ := extremos r
    rw [Nat.pow_succ'] at t1
    rw [List.sum_cons] at u ⊢
    obtain ⟨q,A,_,P⟩ := rigido x y base (by omega) s t1 p (by omega)
    obtain ⟨z,B,E⟩ := ih (by omega)
    refine ⟨q+z,.paso (by omega) P B,?_⟩
    rw [EntradaDirecta.sumarPeso,p]
    omega

theorem reducir {h k a e t c g : Nat} {L : List Nat} (v : 20≤h)
    (r : Lista h k a e t c g L) (u : L.sum≤400) (b : 9≤L.length) :
    h≤26 ∧ ∀ i ∈ L, i∈duraciones := by
  obtain ⟨x,y,l,_,t1,s,p,d⟩ := extremos r
  rw [Nat.pow_succ'] at t1
  have base : 1048576≤2^h := Nat.pow_le_pow_right (by decide : 0<2) v
  obtain ⟨q,A,P,_⟩ := rigido x y base l (s (by omega)) t1 p u
  obtain ⟨z,B,E⟩ := pesos v r u
  rw [show q=z by omega] at P
  obtain ⟨f,i,m,w⟩ := nueve B u P b
  have := d i m
  exact ⟨by omega,f⟩

#print axioms extremos
#print axioms pesos
#print axioms reducir
end NueveEnlace
