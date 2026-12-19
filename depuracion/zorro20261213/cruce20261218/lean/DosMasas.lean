import LeyDesfase

/-!
  En cada residuo de la lista hay dos cantidades no negativas
  detectables por lecturas finitas. Su soporte es exacto.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}
open Filter Topology Longitud CollatzLocal.Power
open scoped Classical
noncomputable section
variable {p ε : ℝ}
open Auditoria

def periodica (r : ℕ) := ley (fun m => m%MF=r ∧ Futuro.repite m)
def fugitiva (r : ℕ) := ley (fun m => m%MF=r ∧ ¬ Futuro.repite m)

theorem dos (r : ℕ) : carga r = periodica r + fugitiva r :=
  separar (fun m => m%MF=r) Futuro.repite

theorem positiva (r : ℕ) : 0<periodica r ↔ ∃ m, Minimo m ∧ m%MF=r ∧ Futuro.repite m :=
  soporte

theorem escapa (r : ℕ) : 0<fugitiva r ↔ ∃ m, Minimo m ∧ m%MF=r ∧ ¬Futuro.repite m :=
  soporte

theorem retira_dos (hr : r∈padres) :
    Retira MF r ↔ periodica r=0 ∧ fugitiva r=0 := by
  rw [←Raices.retira hr,dos]
  have h1 : 0≤periodica r := no_neg _
  have h2 : 0≤fugitiva r := no_neg _
  constructor
  · intro h
    constructor <;> linarith
  rintro ⟨h1,h2⟩
  rw [h1,h2,add_zero]

variable {v : ℕ → Bool}
theorem limite_ciclo (hv : clasifica_bien v) (r : ℕ) :
    Todas (fun y => etiqueta y%MF=r ∧ v y) (periodica r) := by
  have h := frecuencia (fun m c => m%MF=r ∧ c) hv
  unfold consulta peso at h
  simpa only [modo,decide_eq_true_iff,periodica,fugitiva] using h

theorem limite_fuga (hv : clasifica_bien v) (r : ℕ) :
    Todas (fun y => etiqueta y%MF=r ∧ ¬ v y) (fugitiva r) := by
  have h := frecuencia (fun m c => m%MF=r ∧ ¬c) hv
  unfold consulta peso at h
  simpa only [modo,decide_eq_true_iff,periodica,fugitiva] using h

theorem iguales (r : ℕ) :
    Todas (fun y => etiqueta y%MF=r ∧ repitio y) (periodica r) ∧
    Todas (fun y => etiqueta y%MF=r ∧ ¬ repitio y) (fugitiva r) ∧
    Todas (fun y => etiqueta y%MF=r ∧ ciclo y (salida y)) (periodica r) ∧
    Todas (fun y => etiqueta y%MF=r ∧ ¬ ciclo y (salida y)) (fugitiva r) :=
  ⟨limite_ciclo directo r,limite_fuga directo r,
    limite_ciclo (destino (fun _ => le_rfl)) r,limite_fuga (destino (fun _ => le_rfl)) r⟩

theorem partes :
    atomo 1 + ∑ r∈padres, periodica r + ∑ r∈padres, fugitiva r=1 := by
  rw [add_assoc,←sum_add_distrib]
  simpa only [←dos] using (show atomo 1 + ∑ r∈padres,carga r=1 from Raices.particion)

#print axioms dos
#print axioms positiva
#print axioms escapa
#print axioms retira_dos
#print axioms iguales
#print axioms partes
end
end Desfase
