import CoberturaLarga

/-!
  Para d pequeño se calculan las excepciones por el mismo descuento.
  Sólo se recorren los 15 restos de la primera copia. El último tramo
  directo, con d=9 y separación 8, visita 3840 orígenes.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def gs : List ℕ := [1,5,7,10,17,25,37,55,82,41,61,91,136,68,34]
def acierto (d x : ℕ) := gs.any fun g => (x+g)%2^d==0

def primero (d : ℕ) : ℕ → ℕ → Bool
  | 0, x => acierto d (T x)
  | i+1, x => !acierto d (T x) && primero d i (T x)

def marcaC (d i x : ℕ) := if primero d i x then 1 else 0

def filas (d i : ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => filas d i r j+marcaC d i (r+2^d*j)

def varias (d i : ℕ) : ℕ :=
  (gs.map fun g => filas d i (espejo d g) (2^(i+1))).sum

theorem ok (d x : ℕ) : acierto d x=true ↔ copia d x := by
  have he : gs.toFinset=fases := by decide +kernel
  simp only [acierto,List.any_eq_true,beq_iff_eq,copia,←he,List.mem_toFinset,
    Nat.dvd_iff_mod_eq_zero]

def sigueHasta (d i x : ℕ) := copia d (iterar (i+1) x) ∧
  ∀ j, 0 < j → j < i+1 → ¬copia d (iterar j x)

theorem acierta (d i x : ℕ) : primero d i x=true ↔ sigueHasta d i x := by
  induction i generalizing x with
  | zero => rw [primero,ok];exact ⟨fun h => ⟨h,fun _ _ _ => by omega⟩,fun h => h.1⟩
  | succ i ih =>
    rw [primero,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,ok,ih]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨hb.1,?_⟩
      rintro (_|(_|j)) hj he
      · omega
      · exact ha
      exact hb.2 (j+1) (by omega) (by omega)
    intro h
    exact ⟨h.2 1 (by omega) (by omega),h.1,fun j hj ht =>
      h.2 (j+1) (by omega) (by omega)⟩

theorem filaC (d i r j : ℕ) : (filas d i r j:ℝ) =
    ∑ l∈range j, marca (sigueHasta d i) (r+2^d*l) := by
  induction j with
  | zero => simp [filas]
  | succ j ih =>
    rw [filas,sum_range_succ,Nat.cast_add,ih]
    simp [marca,marcaC,acierta]

theorem variasC (d i : ℕ) : (varias d i:ℝ) =
    ∑ g∈fases, ∑ l∈range (2^(i+1)), marca (sigueHasta d i) (espejo d g+2^d*l) := by
  have he : gs.toFinset=fases := by decide +kernel
  have hn : gs.Nodup := by decide +kernel
  rw [varias,←he,List.sum_toFinset _ hn]
  simp [Function.comp_def,filaC]

theorem directa (hd : 6≤d) (i : ℕ) :
    descuento d i = (varias d i:ℝ)/2^(i+1+d) := by
  have hu : Set.InjOn (espejo d) ↑fases := by
    apply card_image_iff.mp
    rw [←firmas,seis hd,vueltas.1]
  have he (r : ℕ) :
      (∑ l∈range (2^(i+1)), marca (proxima d (i+1)) (r+2^d*l)) =
      if copia d r then (∑ l∈range (2^(i+1)), marca (sigueHasta d i) (r+2^d*l)) else 0 := by
    have ht (l : ℕ) : proxima d (i+1) (r+2^d*l) ↔ copia d r ∧ sigueHasta d i (r+2^d*l) :=
      and_congr_left' (by rw [add_comm,repite])
    by_cases h : copia d r <;> simp [marca,ht,h]
  unfold descuento mediaB
  rw [variasC]
  congr 1
  rw [add_comm (i+1),pow_add,suma_rectangular]
  simp_rw [he]
  rw [←sum_filter,firmas,sum_image hu]

#print axioms ok
#print axioms acierta
#print axioms filaC
#print axioms variasC
#print axioms directa
end
end Baile.Solape
