/- Ventaja no acotada entre encuentros finitos del mismo origen. -/
import SalidaComun
namespace SalidaIndice
open FijoP SieteRelojes Salidas PruebaM

def Ventaja (r t c N : Nat) :=
  ∃ H L, H≤L ∧ ∀ d, 1≤d → d≤7 →
    iterar L (punto r t)=iterar L (destino (punto r t) d) ∧
    (if Elegido c d then iterar H (punto r t)=iterar H (destino (punto r t) d)
    else ∀ i j, i≤H+N → j≤H+N →
      iterar i (punto r t)≠iterar j (destino (punto r t) d))

theorem ventaja {t N : Nat} (ht : t%2=1) :
    ∃ b P, 0<P ∧ ∀ j, Ventaja (b+P*j) t (fase t) N := by
  let k := 768+3*N
  obtain ⟨h,b,_,hh⟩ := todos ht (by unfold k; omega : 768≤k)
  refine ⟨b,2^(k-2+h),Nat.two_pow_pos _,?_⟩
  intro j
  let r := b+2^(k-2+h)*j
  let c := fase t
  have h0 := hh j
  have hp : pasos c≤256 := by unfold pasos; split <;> decide
  have hl : pasos c≤coste k (pasos c) 7 := creciente _ _ (by decide : 0≤7)
  refine ⟨tiempo r+(k+pasos c),tiempo r+(k+coste k (pasos c) 7),by omega,?_⟩
  intro d hd hu
  refine ⟨comun h0 hd hu,?_⟩
  have hd' := h0.1.2.1 d hd hu
  by_cases he : Elegido (fase t) d
  · rw [if_pos he] at hd' ⊢
    exact hd'.2
  rw [if_neg he] at hd' ⊢
  intro i l hi hj heq
  change ¬Reune r t d (k+k/3) at hd'
  exact hd' ⟨i,l,by unfold k at *; omega,by unfold k at *; omega,heq⟩

theorem quinto (N : Nat) :
    ∃ b P, 0<P ∧ ∀ j, ∃ H L, H≤L ∧
      let y := punto (b+P*j) 1
      iterar H y=iterar H (destino y 5) ∧
      ∀ d, 1≤d → d≤7 → iterar L y=iterar L (destino y d) ∧
        (d≠5 → ∀ i l, i≤H+N → l≤H+N → iterar i y≠iterar l (destino y d)) := by
  obtain ⟨b,P,hP,h⟩ := ventaja (N:=N) (t:=1) (by decide)
  refine ⟨b,P,hP,?_⟩
  intro j
  obtain ⟨H,L,hL,hh⟩ := h j
  have hf := (hh 5 (by decide) (by decide)).2
  rw [if_pos (by decide : Elegido (fase 1) 5)] at hf
  refine ⟨H,L,hL,hf,?_⟩
  intro d hd hu
  obtain ⟨he,hl⟩ := hh d hd hu
  refine ⟨he,fun hn => ?_⟩
  have hne : ¬Elegido (fase 1) d := by
    rw [show fase 1=3 by decide]
    unfold Elegido
    omega
  rwa [if_neg hne] at hl

#print axioms ventaja
#print axioms quinto


def AcotadoZ (r t k : Nat) :=
  let h := 815+2*r+3+k
  let L := h+23*256+16*(4*k/11)+52
  (∀ i j, i≤h+(4*k-32)/11 → j≤h+(4*k-32)/11 →
    iterar i (Z (b r t))≠iterar j (Z (b r t+4))) ∧
  iterar L (Z (b r t))=iterar L (Z (b r t+4))

theorem mersenne {t k : Nat} (ht : t%2=1) (hf : fase t=3) (hk : 768≤k) :
    ∃ a P, 0<P ∧ ∀ j, AcotadoZ (a+P*j) t k := by
  obtain ⟨H,a,_,ha⟩ := todos ht hk
  refine ⟨a,2^(k-2+H),Nat.two_pow_pos _,?_⟩
  intro j
  let r := a+2^(k-2+H)*j
  have hv : Final r t 3 k := by rw [←hf]; exact ha j
  change AcotadoZ r t k
  constructor
  · intro i l hi hl he
    rw [←(desde_z r t i).1,←(desde_z r t l).2] at he
    exact hv.1.2.2 rfl ⟨54+i,54+l,by unfold tiempo; omega,by unfold tiempo; omega,he⟩
  have hh := hv.2 1 (by decide) (by decide)
  dsimp only at hh
  have hc : coste k (pasos 3) 1=23*256+16*(4*k/11)+52 := rfl
  rw [hc,show tiempo r+(k+(23*256+16*(4*k/11)+52))=
    54+(815+2*r+3+k+23*256+16*(4*k/11)+52) by unfold tiempo; omega,
    (desde_z _ _ _).1,(desde_z _ _ _).2] at hh
  exact hh

#print axioms mersenne
end SalidaIndice
