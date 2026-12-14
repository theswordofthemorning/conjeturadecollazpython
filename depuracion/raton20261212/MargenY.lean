/- El óptimo en los índices exponenciales de Y alrededor de 12. -/
import MargenIndice
namespace SeparacionP
open Salidas TresUnos PositivasP SieteRelojes PruebaM

def Indice (D s k : Nat) :=
  (∀ t, 0<t → ∀ d, 1≤d → d≤D → ∀ i j, i≤s+57+k → j≤s+57+k →
    let y := Y (12+2^s*t)
    iterar i y≠iterar j (destino y d)) ∧
  ∃ d v, 1≤d ∧ d≤D ∧ v<2^(k+1) ∧ ∀ t,
    let y := Y (12+2^s*(v+2^(k+1)*t))
    iterar (s+57+(k+1)) y=iterar (s+57+(k+1)) (destino y d)

set_option exponentiation.threshold 1100

theorem indice {D s k : Nat} (hd : D≤7) (hs : 815≤s) (hk : k≤40)
    (hb : Corte D (Y 12) (s+57) k) : Indice D s k := by
  constructor
  · intro t ht d h1 h2 i j hi hj y he
    obtain ⟨q,hq⟩ := PruebaM.factor s t
    have hp : 1<9^(2^s*t) := Nat.one_lt_pow (Nat.ne_of_gt
      (Nat.mul_pos (Nat.two_pow_pos _) ht)) (by decide)
    have hpos : 0<q := by
      by_cases h : q=0
      · rw [h,Nat.mul_zero,Nat.add_zero] at hq
        omega
      omega
    have ht' : 0<27*9^12*q := Nat.mul_pos (by decide) hpos
    have hl : 32768*(2^(872+k)*destino (Y 12) 7)<3^872 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32768 (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : 872+k≤872+40)))) (by decide)
    have hn := propagar hl (s-815)
    rw [show 872+(s-815)=s+57 by omega] at hn
    unfold y at he
    rw [traslado_y hq] at he
    obtain ⟨hij,hp'⟩ := sincronizar (by decide) (ciclos doce) (by omega)
      (Nat.lt_of_lt_of_le hn (Nat.le_mul_of_pos_right _ ht')) (by omega : d≤7) hi hj he
    subst j
    apply hb.1
    refine ⟨⟨d-1,by omega⟩,?_⟩
    dsimp only
    rw [Nat.sub_add_cancel h1]
    exact (exactitud _ _ _ _ _).mpr ⟨_,(dividir _ _ _ _ _).mp (prolongar hi he hp')⟩
  obtain ⟨j,hj⟩ := hb.2
  dsimp only at hj
  obtain ⟨w,hw,ht⟩ := escoger (C:=27*9^12) (by decide) hj
  obtain ⟨v,hv,he⟩ := logaritmo (m:=s) hw
  refine ⟨j.val+1,v,by omega,by omega,hv,?_⟩
  intro t y
  obtain ⟨q,hq⟩ := he t
  unfold y
  rw [traslado_y hq]
  exact ((dividir _ _ _ _ _).mpr (ht q)).1

#print axioms indice


theorem siete {s : Nat} (hs : 815≤s) : Indice 7 s (20+(s+57)%2) := by
  apply indice (by decide) hs (by omega)
  rcases (show s+57=872+2*((s-815)/2) ∨ s+57=873+2*((s-815)/2) by omega) with h|h
  · rw [show (s+57)%2=0 by omega,h]
    exact repetir_corte (by decide) (ciclos doce) (show Corte 7 (Y 12) 872 20 from parY) _
  rw [show (s+57)%2=1 by omega,h]
  exact repetir_corte (by decide) (siguiente (ciclos doce)) (show Corte 7 (Y 12) 873 21 from imparY) _

theorem uno {s : Nat} (hs : 815≤s) : Indice 1 s (39+(s+57)%2) := by
  apply indice (by decide) hs (by omega)
  rcases (show s+57=872+2*((s-815)/2) ∨ s+57=873+2*((s-815)/2) by omega) with h|h
  · rw [show (s+57)%2=0 by omega,h]
    exact repetir_corte (by decide) (ciclos doce) parUno _
  rw [show (s+57)%2=1 by omega,h]
  exact repetir_corte (by decide) (siguiente (ciclos doce)) imparUno _

#print axioms siete
#print axioms uno


theorem derecha (j : Nat) : iterar 54 (destino (Y j) 1)=Z (36+2*j) := by
  have hh := (PuentesP.cortes (t:=9^j) (show PuentesP.Fila 16180 54 32 1 36 by decide +kernel)
    (Nat.pow_pos (by decide))).2
  change iterar 54 (destino (Y j) 1)=PuentesP.Sitio 1 36 (9^j) at hh
  rw [hh]
  unfold PuentesP.Sitio Z
  rw [Nat.pow_add,Nat.pow_mul]

def BordeZ (s k : Nat) :=
    (∀ t, 0<t → ∀ i j, i≤s+3+k → j≤s+3+k →
      let b := 56+2^(s+1)*t
      iterar i (Z b)≠iterar j (Z (b+4))) ∧
    ∃ v, v<2^(k+1) ∧ ∀ t,
      let b := 56+2^(s+1)*(v+2^(k+1)*t)
      iterar (s+3+(k+1)) (Z b)=iterar (s+3+(k+1)) (Z (b+4))

theorem traducir (s t : Nat) :
    let a := 12+2^s*t
    let b := 56+2^(s+1)*t
    iterar 54 (Y a)=Z b ∧ iterar 54 (destino (Y a) 1)=Z (b+4) := by
  dsimp only
  rw [a_z,derecha,Nat.pow_succ',Nat.mul_assoc]
  exact ⟨congrArg Z (by omega),congrArg Z (by omega)⟩

theorem despues {s k : Nat} (h : Indice 1 s k) : BordeZ s k := by
  constructor
  · intro t ht i j hi hj b he
    have hf := h.1 t ht 1 (by decide) (by decide) (54+i) (54+j) (by omega) (by omega)
    dsimp only at hf
    rw [sumar,sumar 54 j,(traducir s t).1,(traducir s t).2] at hf
    exact hf he
  obtain ⟨d,v,hd,hu,hv,hg⟩ := h.2
  refine ⟨v,hv,?_⟩
  intro t b
  have hf := hg t
  dsimp only at hf
  rw [show d=1 by omega,show s+57+(k+1)=54+(s+3+(k+1)) by omega,
    sumar,sumar 54 _ (destino _ _),(traducir s _).1,(traducir s _).2] at hf
  exact hf

theorem mersenne {s : Nat} (hs : 815≤s) : BordeZ s (39+(s+57)%2) :=
  despues (uno hs)

#print axioms mersenne
end SeparacionP
