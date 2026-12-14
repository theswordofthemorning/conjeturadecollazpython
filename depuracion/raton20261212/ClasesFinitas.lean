/- Las clases de reunión con igualdad de pesos son finitas, sin suponer llegada. -/
import ProductoMarcas

namespace Extensiones
open Salidas TresUnos PruebaM

def Primera (i b t : ℕ) :=
  marca t i=marca t b ∧ ∀ j, j<t → iterar j (U i)≠iterar j (U b)

theorem reducir_cita {i b : ℕ} (h : Comparten i b) : ∃ t, Primera i b t := by
  obtain ⟨m,hm⟩ := h
  let P := fun j => marca j i=marca j b
  have he : ∃ j, P j := ⟨m,hm⟩
  let t := Nat.find he
  have ht : marca t i=marca t b := Nat.find_spec he
  refine ⟨t,ht,?_⟩
  intro j hj hv
  apply Nat.find_min he hj
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
  have hq := congrArg Prod.snd ht
  simp only [marca,hd,InicioTernario.peso_suma,hv] at hq
  simp only [P,marca,Prod.mk.injEq,hv]
  refine ⟨trivial,?_⟩
  omega

theorem desplazar {x y j k : ℕ} (h : iterar j x=iterar k y) (d : ℕ) :
    iterar (j+d) x=iterar (k+d) y := by rw [sumar,sumar k d,h]

theorem ciclo_previo {x t : ℕ} (h : ¬Simple x t) :
    ∃ p, 0<p ∧ iterar (t-1+p) x=iterar (t-1) x := by
  have he : ∃ i j, i<j ∧ j<t ∧ iterar i x=iterar j x := by
    by_contra hf
    apply h
    intro i j hi hj hg
    rcases Nat.lt_trichotomy i j with hd|hd|hd
    · exact False.elim (hf ⟨i,j,hd,hj,hg⟩)
    · exact hd
    exact False.elim (hf ⟨j,i,hd,hi,hg.symm⟩)
  obtain ⟨i,j,hij,hj,heq⟩ := he
  have ha := desplazar heq (t-1-i)
  rw [show i+(t-1-i)=t-1 by omega,show j+(t-1-i)=t-1+(j-i) by omega] at ha
  exact ⟨j-i,by omega,ha.symm⟩

theorem vueltas_previa {x t p : ℕ} (h : iterar (t+p) x=iterar t x) (q : ℕ) :
    iterar (t+p*q) x=iterar t x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,sumar,ih,←sumar]
    exact h

theorem algun_simple {i b t : ℕ} (ht : Primera i b t) :
    Simple (U i) t ∨ Simple (U b) t := by
  by_cases hi : Simple (U i) t
  · exact Or.inl hi
  right
  by_contra hb
  have hp : 0<t := by
    by_contra hh
    exact hi (by intro a c ha hc; omega)
  obtain ⟨p,hp1,he⟩ := ciclo_previo hi
  obtain ⟨q,hq1,hf⟩ := ciclo_previo hb
  have hm : 0<p*q := Nat.mul_pos hp1 hq1
  have hh := desplazar (show iterar t (U i)=iterar t (U b) from congrArg Prod.fst ht.1) (p*q-1)
  rw [show t+(p*q-1)=t-1+p*q by omega,vueltas_previa he, Nat.mul_comm p q,vueltas_previa hf] at hh
  exact ht.2 _ (by omega) hh

theorem antes_periodica {i u v : ℕ} (hu : u<v)
    (he : iterar u (U i)=iterar v (U i)) :
    ∃ k, ∀ b t, 0<b → Primera i b t → t≤k := by
  obtain ⟨n,hn⟩ := ajuste_periodico hu he (2*topeS)
  refine ⟨n+v,?_⟩
  intro b t hb ht
  by_contra hk
  have hs := (algun_simple ht).resolve_left (fun ha =>
    (Nat.ne_of_lt hu) (ha u v (by omega) (by omega) he))
  have hp : ∀ j, 0< iterar j (U b) := by
    intro j
    induction j with
    | zero => exact positivo_u hb
    | succ j ih =>
      rw [sumar j 1]
      simp only [iterar]
      unfold T
      split <;> omega
  have hc := acotar_ajuste (m:=0) hs (by intro j _; simpa using (show 1 ≤ iterar j (U b) from hp j))
  rw [pow_zero,mul_one,←ajuste_igual ht.1] at hc
  exact hn.not_ge (le_trans ((ajuste_estricto i).monotone (by omega : n≤t)) hc)

theorem cortar_valor {i : ℕ} (hi : Function.Injective (fun j => iterar j (U i))) (y : ℕ) :
    ∃ N, ∀ b t, Primera i b t → N<t → ∀ k, k<t → iterar k (U b)≠y := by
  by_cases h : ∃ r s, iterar r y=iterar s (U i)
  · obtain ⟨r,s,he⟩ := h
    refine ⟨s,?_⟩
    intro b t ht hs k hk hv
    have hq := desplazar (show iterar t (U i)=iterar t (U b) from congrArg Prod.fst ht.1) r
    have hh : iterar (k+r) (U b)=iterar s (U i) := by rw [sumar,hv,he]
    have hu := desplazar hh (t-k)
    rw [show k+r+(t-k)=t+r by omega] at hu
    have hf := hi (hq.trans hu)
    rw [show k+r=s by omega] at hh
    exact ht.2 s hs hh.symm
  refine ⟨0,?_⟩
  intro b t ht _ k hk hv
  apply h
  refine ⟨t-k,t,?_⟩
  rw [←hv,←sumar,Nat.add_sub_of_le (Nat.le_of_lt hk)]
  exact (show iterar t (U i)=iterar t (U b) from congrArg Prod.fst ht.1).symm

theorem cortar_bajos {i : ℕ} (hi : Function.Injective (fun j => iterar j (U i))) (h : ℕ) :
    ∃ N, ∀ b t, Primera i b t → N<t → ∀ k, k<t → h≤ iterar k (U b) := by
  induction h with
  | zero => exact ⟨0,fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := cortar_valor hi h
    refine ⟨n+m,?_⟩
    intro b t ht hh k hk
    have hl := hn b t ht (by omega) k hk
    have hu := hm b t ht (by omega) k hk
    omega

theorem antes_inyectiva {i : ℕ} (hi : Function.Injective (fun j => iterar j (U i))) :
    ∃ k, ∀ b t, 0<b → Primera i b t → t≤k := by
  have hp : (0:ℝ)<logMarca i 1 := by
    have := ajuste_estricto i (by decide : 0<1)
    rwa [ajuste_cero] at this
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*topeS/logMarca i 1) (by norm_num : (1:ℝ)<2)
  have hh : 2*topeS < logMarca i 1 * 2^m := by
    rw [mul_comm (logMarca i 1)]
    exact (div_lt_iff₀ hp).mp hm
  obtain ⟨n,hn⟩ := cortar_bajos hi (2^(100*m))
  refine ⟨n,?_⟩
  intro b t _ ht
  by_contra hl
  have hq : iterar t (U i)=iterar t (U b) := congrArg Prod.fst ht.1
  have hs : Simple (U b) t := by
    intro a c _ _ he
    have hz := desplazar he t
    rw [Nat.add_comm a t,Nat.add_comm c t,sumar t a,sumar t c,←hq,←sumar,←sumar] at hz
    have := hi hz
    omega
  have hc := acotar_ajuste hs (hn b t ht (by omega))
  rw [←ajuste_igual ht.1] at hc
  exact hh.not_ge (le_trans (mul_le_mul_of_nonneg_right ((ajuste_estricto i).monotone
    (show 1≤t by omega)) (by positivity)) hc)

theorem plazo_clase (i : ℕ) : ∃ k, ∀ b t, 0<b → Primera i b t → t≤k := by
  by_cases h : ∃ u v, u<v ∧ iterar u (U i)=iterar v (U i)
  · obtain ⟨u,v,hu,he⟩ := h
    exact antes_periodica hu he
  apply antes_inyectiva
  intro a b he
  rcases Nat.lt_trichotomy a b with h1|h1|h1
  · exact False.elim (h ⟨a,b,h1,he⟩)
  · exact h1
  exact False.elim (h ⟨b,a,h1,he.symm⟩)

theorem clase_finita (i : ℕ) :
    ∃ k, ∀ b, 0<b → (Comparten i b ↔ 2*b≤2*i+k ∧ marca k i=marca k b) := by
  obtain ⟨k,hk⟩ := plazo_clase i
  refine ⟨k,fun b hb => ⟨fun he => ?_,fun h => ⟨k,h.2⟩⟩⟩
  obtain ⟨t,ht⟩ := reducir_cita he
  have hh := conservar (hk b t hb ht) ht.1
  have hq := congrArg Prod.snd hh
  simp only [marca] at hq
  have := peso_le k (U i)
  exact ⟨by omega,hh⟩

end Extensiones

#print axioms Extensiones.antes_inyectiva
#print axioms Extensiones.antes_periodica
#print axioms Extensiones.plazo_clase
#print axioms Extensiones.clase_finita
