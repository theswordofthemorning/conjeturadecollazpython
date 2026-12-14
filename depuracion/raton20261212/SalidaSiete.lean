/- Hacer finitos los siete plazos dentro de cada prefijo de salida. -/
import SalidaExacta
namespace SalidaIndice
open FijoP Fuego Salidas TresUnos SieteRelojes

def DatosCota (c d : Nat) :=
  let f := huella 460 (negativo c d)
  21≤(huella 33 f.1).2 ∧ ∀ i : Fin 33, let v := huella i.val f.1
    v.1≤136 ∧ 11*desfase c (460+i.val)≤11*(v.2+f.2+grupo d)+4*(460+i.val)

instance (c d : Nat) : Decidable (DatosCota c d) := by
  unfold DatosCota
  dsimp only
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem tabla_cota : ∀ j : Fin 7, DatosCota 3 (j.val+1) ∧ DatosCota 5 (j.val+1) := by
  decide +kernel

theorem limites {c d k : Nat} (hc : c=3 ∨ c=5) (hd : 1≤d) (hu : d≤7) (hk : 460≤k) :
    let f := huella k (negativo c d)
    f.1≤136 ∧ 11*desfase c k≤11*(f.2+grupo d)+4*k := by
  have h := tabla ⟨d-1,by omega⟩
  have h' := tabla_cota ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at h h'
  obtain ⟨ht,hl⟩ : Certificado c d ∧ DatosCota c d := by
    rcases hc with rfl|rfl
    · exact ⟨h.1,h'.1⟩
    exact ⟨h.2,h'.2⟩
  obtain ⟨ha,_⟩ := ht
  obtain ⟨hp,hi⟩ := hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  dsimp only
  rw [partir]
  dsimp only
  clear hk
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<33
    · exact hi ⟨n,hn⟩
    have hv := ih (n-33) (by omega)
    rw [show n=33+(n-33) by omega,partir 33,ha]
    dsimp only
    unfold desfase at hv ⊢
    exact ⟨hv.1,by omega⟩

theorem cotas {c d k : Nat} (hc : c=3 ∨ c=5) (hd : 1≤d) (hu : d≤7) (hk : 460≤k) :
    let f := huella k (negativo c d)
    f.1≤136 ∧ desfase c k≤f.2+grupo d+4*k/11 ∧ f.2+grupo d≤desfase c k+4*k/11 := by
  obtain ⟨ha,hb⟩ := limites hc hd hu hk
  have ht := permanente hc hd hu hk
  unfold Control at ht
  dsimp only
  split at ht <;> exact ⟨ha,by omega,by omega⟩

#print axioms cotas


def Cierra (c k h n d : Nat) :=
  ∀ z, z+c=2^k*n → iterar (k+h) (2+z)=iterar (k+h) (1+3^(grupo d)*z)

def tope (k h : Nat) := 23*h+16*(4*k/11)+52

theorem avanzar {c d k p : Nat} (hc : c=3 ∨ c=5) (hd : 1≤d) (hu : d≤7)
    (hk : 460≤k) (hp : 0<p) (h : Nat) :
    ∃ l w, h+l≤tope k h ∧ w<2^l ∧
      ∀ v, Cierra c k (h+l) (p+2^h*(w+2^l*v)) d := by
  let x := 2^k*p-c
  have hz : x+c=2^k*p := by
    have h8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k)
    have := Nat.le_mul_of_pos_right (2^k) hp
    unfold x
    omega
  have h2 : 1+3^(grupo d)*x+negativo c d=2^k*(3^(grupo d)*p) := by
    rw [Nat.mul_left_comm (2^k),←hz,Nat.mul_add,Nat.mul_comm (3^(grupo d)) c]
    unfold negativo
    have := Nat.mul_pos (by omega : 0<c) (Nat.pow_pos (n:=grupo d) (by decide : 0<3))
    omega
  obtain ⟨h1,hw,_⟩ := estado hc hd hu hk hz
  have h3 := imitar _ _ _ _ h2
  rw [←Nat.mul_assoc,←Nat.pow_add] at h3
  obtain ⟨hs,hl,hr⟩ := cotas hc hd hu hk
  obtain ⟨l,w,hb,ha,he⟩ := Dirigir.prolongar h1 (by decide) h3 hs
    (by decide : 1%2=1) hl hr h
  refine ⟨l,w,by unfold tope; omega,ha,?_⟩
  intro v z hv
  let y := w+2^l*v
  have hj : z=x+2^k*(2^h*y) := by
    rw [Nat.mul_add,←hz] at hv
    unfold y
    omega
  have ht := he v
  simp only [Nat.mul_one] at ht
  rw [hj,←Nat.add_assoc 2,Nat.mul_add (3^(grupo d)),←Nat.add_assoc 1,
    Nat.mul_left_comm (3^(grupo d)) (2^k),sumar,sumar k _ (1+_+_),
    trasladar,trasladar,hw,peso_imitar h2,
    Nat.mul_left_comm (3^(desfase c k)) (2^h),Nat.mul_left_comm (3^(grupo d)) (2^h),
    Nat.mul_left_comm (3^_) (2^h),←Nat.mul_assoc (3^_) (3^(grupo d)),←Nat.pow_add]
  exact ht

#print axioms avanzar


def coste (k h : Nat) : Nat → Nat
  | 0 => h
  | i+1 => tope k (coste k h i)

theorem creciente (k h : Nat) {i j : Nat} (hij : i≤j) : coste k h i≤coste k h j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he]; exact Nat.le_refl _
    have := ih (by omega)
    rw [coste]
    unfold tope
    omega

theorem anidar (p h l v w b t : Nat) :
    p+2^h*(v+2^l*(w+2^b*t))=p+2^h*v+2^(h+l)*(w+2^b*t) := by
  rw [Nat.mul_add (2^h),Nat.pow_add 2 h l,Nat.mul_assoc (2^h),Nat.add_assoc]

theorem armar {c k p : Nat} (hc : c=3 ∨ c=5) (hk : 460≤k) (hp : 0<p)
    (h D : Nat) (hD : D≤7) :
    ∃ l v, h+l≤coste k h D ∧ v<2^l ∧ ∀ j d, 1≤d → d≤D →
      ∃ e, e≤coste k h d ∧ Cierra c k e (p+2^h*(v+2^l*j)) d := by
  induction D with
  | zero =>
    refine ⟨0,0,by simp [coste],by decide,?_⟩
    intro j d hd hu
    omega
  | succ D ih =>
    obtain ⟨l,v,hl,hv,hg⟩ := ih (by omega)
    obtain ⟨b,w,hb,hw,he⟩ := avanzar hc (by omega : 1≤D+1) hD hk
      (by omega : 0<p+2^h*v) (h+l)
    have hh : h+l+b≤coste k h (D+1) := by
      rw [coste]
      unfold tope at hb ⊢
      omega
    refine ⟨l+b,v+2^l*w,by omega,?_,?_⟩
    · have := Nat.mul_le_mul_left (2^l) (show w+1≤2^b from hw)
      rw [Nat.mul_succ,←Nat.pow_add] at this
      omega
    intro j d hd hu
    rw [Nat.pow_add 2 l b,Nat.mul_assoc (2^l),Nat.add_assoc v,←Nat.mul_add]
    by_cases hc' : d≤D
    · exact hg _ d hd hc'
    rw [anidar,show d=D+1 by omega]
    exact ⟨h+l+b,hh,he j⟩

#print axioms armar
end SalidaIndice
