/- Puente entre cualquier fase, el mínimo de la vuelta y la distancia de
   Hamming. La convergencia verificada hasta 2^71 se recibe como hipótesis. -/
import OchentaDos
namespace Camaleonas
open Salidas Copa Finset

def Verificacion71 : Prop := ∀ z : ℕ, 0<z → z<2^71 → Llega z

theorem cantidad_desacuerdos (n x y : ℕ) :
    desacuerdos n x y =
     ∑ i ∈ range n, if iterar i x%2=iterar i y%2 then 0 else 1 := by
  induction n generalizing x y with
  | zero => simp [desacuerdos,ventajas]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [iterar]
    refine Eq.trans ?_ (congrArg (fun t : ℕ => t + if x%2=y%2 then 0 else 1) (ih (T x) (T y)))
    unfold desacuerdos
    rw [ventajas,ventajas]
    unfold ventaja
    split <;> split <;> split <;> omega

theorem indice_minimo {n x : ℕ} (hn : 0<n) (hv : iterar n x=x) :
    ∃ i, i<n ∧ ∀ t, iterar i x ≤ iterar t (iterar i x) := by
  classical
  have he : ∃ m, ∃ i, iterar i x=m := ⟨x,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec he
  have hm : iterar (j%n) x=Nat.find he := by
    have hh : iterar (n*(j/n)+j%n) x=Nat.find he := by
      rw [Nat.add_comm,Nat.mod_add_div,hj]
    rwa [sumar,PasoGiro.vueltas hv] at hh
  refine ⟨j%n,Nat.mod_lt j hn,?_⟩
  intro t
  rw [←sumar,hm]
  exact Nat.find_min' he ⟨j%n+t,rfl⟩

theorem cualquier_fase (hV : Verificacion71) {n x y : ℕ} (hr : Rotacion n x y)
    (hp : 0<x) (hm : ¬Llega x) (hc : n<2^65 ∨ CotaRhin) : 82≤desacuerdos n x y := by
  obtain ⟨i,hi,hl⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨ha,hb⟩ := girar_par hr i (Nat.le_of_lt hi)
  have hx : 2^71≤ iterar i x := by
    apply Nat.le_of_not_gt
    intro ht
    exact hm ((Copa.avanza x i).mp (hV _ (PasoGiro.iterado_positivo hp i) ht))
  rw [←hb]
  rcases hc with hn|hR
  · exact ochenta_dos_finito ha hx hl hn
  exact ochenta_dos hR ha hx hl

theorem giros_propios (hV : Verificacion71) {n x : ℕ} (hp : 0<x)
    (hn : 0<n) (hv : iterar n x=x) (hm : ¬Llega x)
    (hmin : ∀ j, 0<j → j<n → iterar j x≠x) (hc : n<2^65 ∨ CotaRhin)
    (h : ℕ) (hh : 0<h) (ht : h<n) :
    82 ≤ ∑ i ∈ range n, if iterar i x%2=iterar (h+i) x%2 then (0:ℕ) else 1 := by
  have hr : Rotacion n x (iterar h x) := ⟨hn,hv,⟨h,rfl⟩,(hmin h hh ht).symm⟩
  have hg := cualquier_fase hV hr hp hm hc
  rw [cantidad_desacuerdos] at hg
  simpa only [sumar h] using hg

#print axioms cantidad_desacuerdos
#print axioms indice_minimo
#print axioms cualquier_fase
#print axioms giros_propios
#print Verificacion71
#print CotaRhin
#check giros_propios
end Camaleonas
