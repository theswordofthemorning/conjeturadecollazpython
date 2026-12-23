import CodexBSetentaYCuatro

/- Codex B · Las etiquetas completas, incluido el origen de la
   palabra vacía. Sus sumas formales y su cardinal se obtienen
   directamente de la recurrencia. -/
namespace CodexBFilasPorClase
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBPalabrasDeRed CodexBExcesoDeTexto CodexBRecurrenciaDeUves
open CodexBCincoCopias (Valida)
open CodexBSetentaYCuatro (acepta por_clase completo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres extra palabras
variable {i r n : ℕ} {a : ℕ → Bool} {L : List Pieza}

def filas (a : ℕ → Bool) (n i : ℕ) :=
    (padres i).flatMap (fun r=>(palabras a n r).map (Prod.mk r))

theorem pertenece : (r,L)∈filas a n i ↔ r∈padres i ∧ L∈palabras a n r := by
  simp [filas]

theorem distintas (a : ℕ → Bool) (n i : ℕ) : (filas a n i).Nodup := by
  rw [filas,List.nodup_flatMap]
  refine ⟨fun t _=>(CodexBPalabrasDeRed.distintas _ _ _).map
    (fun _ _ e=>(Prod.mk.inj e).2),?_⟩
  apply List.Pairwise.imp _ (distintos i)
  intro r s k
  apply List.disjoint_iff_ne.mpr
  intro u j v h e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp j
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact k (Prod.mk.inj e).1

variable {R : Type*} [CommSemiring R]

theorem suma (X : R) (a : ℕ → Bool) (n i : ℕ) :
    ((filas a n i).map (fun t=>X^exceso t.2)).sum=porClase X a n i := by
  rw [filas,porClase]
  induction padres i with
  | nil => rfl
  | cons r U ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map,List.map_cons,
      List.sum_cons]
    rfl

theorem inicial (X : R) (a : ℕ → Bool) (i : ℕ) :
    porClase X a 0 i=(((padres i).filter a).length:R) := by
  rw [porClase]
  induction padres i with
  | nil => simp
  | cons r U ih =>
    rw [List.map_cons,List.sum_cons,ih,porPadre,palabras,List.filter_cons]
    split <;> simp [masa,exceso,add_comm]

def toda (_ : ℕ) := true

theorem arb (X : R) (p : Valida i) (n : ℕ) :
    porClase X toda n i=secuencia X n*1360 := by
  have h : Plana (porClase X toda 0) 1360 := by
    intro j g
    rw [inicial]
    rw [show toda=(fun _=>true) from rfl,List.filter_true,completo g]
    norm_num
  exact todos X toda h n _ p

theorem seleccion (X : R) (p : Valida i) (n : ℕ) :
    porClase X acepta n i=secuencia X n*74 := by
  have h : Plana (porClase X acepta 0) 74 := by
    intro j g
    rw [inicial,por_clase g]
    norm_num
  exact todos X acepta h n _ p

theorem cuenta (p : Valida i) (n : ℕ) :
    (filas toda n i).length=secuencia 1 n*1360 := by
  rw [←arb (1:ℕ) p,←suma]
  induction filas toda n i with
  | nil => rfl
  | cons v L ih => rw [List.map_cons,List.sum_cons,one_pow,←ih,List.length_cons,add_comm]

def debiles (n i : ℕ) := (filas acepta n i).filter (fun t=>exceso t.2==0)

theorem once (p : Valida i) (n : ℕ) :
    (debiles n i).length=secuencia 0 n*74 := by
  rw [debiles,←seleccion (0:ℕ) p,←suma]
  induction filas acepta n i with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,←ih,List.filter_cons]
    simp only [beq_iff_eq]
    split
    · rename_i h;rw [h,pow_zero,List.length_cons,add_comm]
    rename_i h;rw [zero_pow h,zero_add]

end CodexBFilasPorClase
#print axioms CodexBFilasPorClase.distintas
#print axioms CodexBFilasPorClase.suma
#print axioms CodexBFilasPorClase.seleccion
#print axioms CodexBFilasPorClase.cuenta
#print axioms CodexBFilasPorClase.once
