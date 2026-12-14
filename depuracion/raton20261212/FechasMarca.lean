/- Consecuencias aritméticas de dos presupuestos explícitos para la primera llegada. -/
import DefectoMarca

namespace Extensiones
open Salidas TresUnos

theorem distinto_dos {b : Nat} (hb : 1<b) (t : Nat) : U b≠2^t := by
  have hi : U b%10=0 ∨ U b%10=1 := by
    clear hb
    induction b with
    | zero => decide
    | succ b ih =>
      have h := nueve (b+1)
      rw [Nat.pow_succ,←nueve] at h
      omega
  have hh := Nat.pow_le_pow_right (by decide : 0<9) (show 2≤b by omega)
  have hd := nueve b
  intro he
  rw [he] at hi hd
  have hl : 2^t%5≠0 := by
    clear he hi hd
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ]; omega
  cases t with
  | zero => simp at hd; omega
  | succ t =>
    have h2 : 2^(t+1)%2=0 := by rw [Nat.pow_succ]; omega
    omega

theorem ganar_impar {t x : Nat} (he : iterar t x=1) :
    x=2^t ∨ 3^(peso t x)*(8*x+1)<8*2^t := by
  induction t generalizing x with
  | zero => exact Or.inl he
  | succ t ih =>
    rw [iterar] at he
    rw [peso,Nat.pow_succ 2]
    by_cases hp : x%2=0
    · have hr : x=2*T x := by unfold T; rw [if_pos hp]; omega
      rw [hp,Nat.add_zero]
      rcases ih he with h|h
      · left; omega
      right
      have hh := Nat.mul_le_mul_left (3^peso t (T x)) (show 8*x+1≤2*(8*T x+1) by omega)
      rw [Nat.mul_left_comm] at hh
      omega
    right
    have hr : 2*T x=3*x+1 := by unfold T; rw [if_neg hp]; omega
    have hh := (PodaM.intervalo t (T x)).1
    rw [he,Nat.mul_one] at hh
    rw [show x%2=1 by omega,Nat.pow_succ 3,Nat.mul_assoc]
    have hu := Nat.mul_lt_mul_of_pos_left (show 3*(8*x+1)<16*T x by omega)
      (Nat.pow_pos (by decide : 0<3) (n:=peso t (T x)))
    rw [Nat.mul_left_comm _ 16] at hu
    omega

def ajustado (b t : Nat) := 2*b+peso t (U b)
def Presupuesto (b t p q : Nat) := q*2^t < p*(3^peso t (U b)*U b)

theorem inferior_marca {b t : Nat} (hb : 1<b) (he : iterar t (U b)=1) :
    3^ajustado b t < 8*2^t := by
  have hh := (ganar_impar he).resolve_left (distinto_dos hb t)
  rw [nueve] at hh
  unfold ajustado
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  exact hh

theorem superior_marca {b t p q : Nat} (hp : Presupuesto b t p q) :
    q*(8*2^t)<p*3^ajustado b t := by
  unfold Presupuesto at hp
  unfold ajustado
  rw [Nat.pow_add,Nat.pow_mul,show 3^2=9 by decide,←nueve,Nat.mul_comm (8*U b+1),
      Nat.mul_add (3^_),Nat.mul_left_comm (3^_) 8,Nat.mul_add p,Nat.mul_left_comm p 8,
      Nat.mul_left_comm q 8]
  omega

def Banda (t q : Nat) := 3^q < 8*2^t ∧ 2*(8*2^t)<3*3^q

theorem entre {b t : Nat} (hb : 1<b) (he : iterar t (U b)=1) (hp : Presupuesto b t 3 2) :
    Banda t (ajustado b t) := ⟨inferior_marca hb he,superior_marca hp⟩

theorem cerca {t u q r : Nat} (ht : Banda t q) (hu : Banda u r) (hl : t≤u) (hk : u≤t+2) :
    (u=t ∧ r=q) ∨ (u=t+2 ∧ r=q+1) := by
  have hp : 2^t≤2^u := Nat.pow_le_pow_right (by decide) hl
  have hv := Nat.pow_le_pow_right (by decide : 0<2) hk
  rw [Nat.pow_add] at hv
  obtain ⟨ha,hb⟩ := ht
  obtain ⟨hc,hd⟩ := hu
  have hn : q≤r := by
    apply Classical.byContradiction
    intro hh
    have h := Nat.pow_le_pow_right (by decide : 0<3) (show r+1≤q by omega)
    rw [Nat.pow_succ] at h
    omega
  have hm : r≤q+1 := by
    apply Classical.byContradiction
    intro hh
    have h := Nat.pow_le_pow_right (by decide : 0<3) (show q+2≤r by omega)
    rw [Nat.pow_add] at h
    omega
  by_cases h : r=q
  · rw [h] at hd
    left
    by_cases he : t=u
    · exact ⟨he.symm,h⟩
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤u by omega)
    rw [Nat.pow_succ] at h2
    omega
  have he : r=q+1 := by omega
  rw [he,Nat.pow_succ] at hc
  right
  by_cases hh : u=t+2
  · exact ⟨hh,he⟩
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show u≤t+1 by omega)
  rw [Nat.pow_succ] at h2
  omega

def Pasa (d q : Nat) := 2^d*3^q < 8*4^q

theorem pasar {d q r : Nat} (hp : Pasa d q) (hl : q≤r) : Pasa d r := by
  induction hl with
  | refl => exact hp
  | step _ ih =>
    unfold Pasa at *
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
    omega

theorem escala {t q d : Nat} (he : 2*q=t+d) : 2^d*(8*2^t)=8*4^q := by
  rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_comm,←he,Nat.pow_mul]

theorem pasar_inferior {t q d : Nat} (he : 2*q=t+d) (hh : 3^q<8*2^t) : Pasa d q := by
  have h := Nat.mul_lt_mul_of_pos_left hh (Nat.two_pow_pos d)
  rwa [escala he] at h

theorem maximo_dos {t q d r : Nat} (he : 2*q=t+d) (hh : 2*(8*2^t)<3*3^q) (hr : Pasa d r) :
    q≤r+1 := by
  apply Classical.byContradiction
  intro hi
  have hm := pasar hr (show r≤q-2 by omega)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2≤q by omega)
  rw [Nat.add_comm] at hn
  have h := Nat.mul_lt_mul_of_pos_left hh (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,escala he,Nat.mul_left_comm (2^d),hn,Nat.pow_add 4,Nat.pow_add 3,
    ←Nat.mul_assoc 8,←Nat.mul_assoc (2^d)] at h
  unfold Pasa at hm
  rw [hn,Nat.add_sub_cancel] at hm
  omega

theorem minimo_corto {t q d r : Nat} (he : 2*q=t+d) (hh : 3*(8*2^t)<4*3^q) (hr : Pasa d r) :
    q≤r := by
  apply Classical.byContradiction
  intro hi
  have hm := pasar hr (show r≤q-1 by omega)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 1≤q by omega)
  rw [Nat.add_comm] at hn
  have h := Nat.mul_lt_mul_of_pos_left hh (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,escala he,Nat.mul_left_comm (2^d),hn,Nat.pow_succ 4,Nat.pow_succ 3,
    ←Nat.mul_assoc 8,←Nat.mul_assoc (2^d)] at h
  unfold Pasa at hm
  rw [hn,Nat.add_sub_cancel] at hm
  omega

theorem dos_fechas {b t d r : Nat} (hb : 1<b) (he : EnUno b t d)
    (hp : Presupuesto b t 3 2) (hr : Pasa d r) (hm : ∀ j, Pasa d j → r≤j) :
    t+d=2*r ∨ t+d=2*r+2 := by
  have hh := entre hb he.1 hp
  have hu : 2*ajustado b t=t+d := by unfold ajustado; have := he.2; omega
  have := hm _ (pasar_inferior hu hh.1)
  have := maximo_dos hu hh.2 hr
  omega

theorem fecha_corta {b t d r : Nat} (hb : 1<b) (he : EnUno b t d)
    (hp : Presupuesto b t 4 3) (hr : Pasa d r) (hm : ∀ j, Pasa d j → r≤j) :
    t+d=2*r := by
  have hu : 2*ajustado b t=t+d := by unfold ajustado; have := he.2; omega
  have := hm _ (pasar_inferior hu (inferior_marca hb he.1))
  have := minimo_corto hu (superior_marca hp) hr
  omega

theorem mismo_defecto {a b t u d e : Nat} (ha : 1<a) (hb : 1<b)
    (ht : EnUno a t d) (hu : EnUno b u e)
    (hp : Presupuesto a t 3 2) (hq : Presupuesto b u 3 2) (hl : t≤u) :
    (d=e ↔ u≤t+2) ∧ u≠t+1 := by
  have hi := entre ha ht.1 hp
  have hj := entre hb hu.1 hq
  have hv : 2*ajustado a t=t+d := by unfold ajustado; have := ht.2; omega
  have hw : 2*ajustado b u=u+e := by unfold ajustado; have := hu.2; omega
  have hh := cerca hi hj hl
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro rfl
    have := maximo_dos hw hj.2 (pasar_inferior hv hi.1)
    omega
  · intro h
    have := hh h
    omega
  intro h
  have := hh (by omega)
  omega

set_option exponentiation.threshold 310000
theorem margen_grande : 3^190537 < 2^301994 := by decide +kernel

theorem paso_grande {d q : Nat} (hq : 0<q) (hd : 190537*d≤79080*q+3*190537) :
    Pasa d q := by
  have hp := Nat.pow_lt_pow_left margen_grande (Nat.ne_of_gt hq)
  rw [←Nat.pow_mul, Nat.mul_comm 190537 q,Nat.pow_mul 3,←Nat.pow_mul 2] at hp
  have hl := Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos (d*190537))
  rw [Nat.pow_mul 2 d,←Nat.mul_pow,←Nat.pow_mul 2 d,←Nat.pow_add] at hl
  have hr : 2^(d*190537+301994*q)≤(8*4^q)^190537 := by
    rw [show 8=2^3 by decide,show 4=2^2 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold Pasa
  apply Classical.byContradiction
  intro h
  have := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 190537
  exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le hl hr)) this

theorem corto_hasta {b t d : Nat} (hb : 1<b) (he : EnUno b t d)
    (hp : Presupuesto b t 3 2) (hd : d≤14260579892) : peso t (U b)≤2^35 := by
  have hx : 2*ajustado b t=t+d := by unfold ajustado; have := he.2; omega
  have hr : Pasa d (2^35+3) := paso_grande (by decide) (by omega)
  have hu := maximo_dos hx (superior_marca hp) hr
  unfold ajustado at hu
  omega

def Limites (b : Nat) := ∀ t, iterar t (U b)=1 →
    (∀ j, j<t → iterar j (U b)≠1) →
    Presupuesto b t 3 2 ∧ (peso t (U b)≤2^35 → Presupuesto b t 4 3)

theorem primera_en_uno {b d : Nat} (he : Defecto b d) :
    ∃ t, EnUno b t d ∧ ∀ j, j<t → iterar j (U b)≠1 := by
  obtain ⟨u,hu⟩ := he
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : ∃ j, j<u ∧ iterar j (U b)=1
    · obtain ⟨j,hj,hg⟩ := h
      have := constante hu.1 hg
      exact ih j hj ⟨hg,by have := hu.2; omega⟩
    exact ⟨u,hu,fun j hj hg => h ⟨j,hj,hg⟩⟩

theorem prueba_unica {b d r : Nat} (hb : 1<b) (hp : Limites b)
    (hr : Pasa d r) (hm : ∀ j, Pasa d j → r≤j) :
    Defecto b d ↔ marca (2*r-d) b=(1,r) ∨
      (14260579892<d ∧ marca (2*r-d) b=(4,r+1)) := by
  constructor
  · intro he
    obtain ⟨t,ht,hv⟩ := primera_en_uno he
    obtain ⟨ha,hc⟩ := hp t ht.1 hv
    rcases dos_fechas hb ht ha hr hm with h|h
    · left
      rw [show 2*r-d=t by omega]
      simp only [marca,Prod.mk.injEq]
      exact ⟨ht.1,by have := ht.2; omega⟩
    have hd : 14260579892<d := by
      by_cases hf : d≤14260579892
      · have := fecha_corta hb ht (hc (corto_hasta hb ht ha hf)) hr hm
        omega
      omega
    have hg : d<r := by
      by_cases hh : r≤d
      · have h1 : 8*4^r ≤ 2^d*3^r := by
          have hv1 := Nat.pow_le_pow_right (by decide : 0<2) hh
          have hv2 : 8*2^r ≤ 3^r := by
            have hv3 := ht.2
            have hs : 6≤r := by omega
            obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hs
            rw [hl,Nat.pow_add,Nat.pow_add]
            have := Nat.pow_le_pow_left (by decide : 2≤3) l
            omega
          rw [show 4=2*2 by decide,Nat.mul_pow,Nat.mul_left_comm]
          exact Nat.mul_le_mul hv1 hv2
        exact False.elim ((Nat.not_le_of_lt hr) h1)
      omega
    right
    refine ⟨hd,?_⟩
    let m := 2*r-d
    have hj : t=m+2 := by unfold m; omega
    have h1 := ht.1
    rw [hj,sumar m 2] at h1
    have hn := hv m (by omega)
    have hx : iterar m (U b)=4 := by
      simp only [iterar,T] at h1
      split at h1 <;> split at h1 <;> omega
    have h2 := ht.2
    rw [hj,InicioTernario.peso_suma,hx,show peso 2 4=0 by decide] at h2
    change marca m b=_
    simp only [marca,Prod.mk.injEq]
    exact ⟨hx,by omega⟩
  intro h
  simp only [marca,Prod.mk.injEq] at h
  rcases h with ⟨he,hw⟩|⟨hd,he,hw⟩
  · have hn : d≤2*r := by
      by_cases hh : 2*r<d
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hh)] at he
        exact False.elim (distinto_dos hb 0 he)
      omega
    exact ⟨2*r-d,he,by omega⟩
  have hn : d≤2*r := by
    by_cases hh : 2*r<d
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hh)] at he
      exact False.elim (distinto_dos hb 2 he)
    omega
  refine ⟨2*r-d+2,?_,?_⟩
  · rw [sumar,he]; decide
  rw [InicioTernario.peso_suma,he,show peso 2 4=0 by decide]
  omega

end Extensiones

#print axioms Extensiones.inferior_marca
#print axioms Extensiones.superior_marca
#print axioms Extensiones.dos_fechas
#print axioms Extensiones.fecha_corta
#print axioms Extensiones.mismo_defecto
#print axioms Extensiones.corto_hasta
#print axioms Extensiones.prueba_unica
