import CodexBCuentaExactaDeVentanas

/- Codex B · R273. El instante de aparición de la palabra
   de paridad número t+1, de longitud K≥t, se lee en los t+1
   primeros valores de T. Se cuentan posiciones desde cero. -/
namespace CodexBElRelojDeLasParidades
open Finset
open Salidas (iterar sumar)
open CodexBPrimerasPosicionesDeUnTexto (Igual cuenta)
open CodexBCuentaExactaDeVentanas (completa)
open CodexBCongruenciaDeTramos (distancia)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x i j K N n t : ℕ}
set_option maxHeartbeats 1550000

def bits (x i : ℕ) := iterar i x%2
def Distintos (x t : ℕ) := ∀ i j, i<j → j≤t → iterar i x≠iterar j x
def pares (t : ℕ) :=
  ((range (t+1)) ×ˢ range (t+1)).filter fun p=>p.1<p.2
noncomputable def valor (x : ℕ) (p : ℕ × ℕ) :=
  padicValNat 2 (Nat.dist (iterar p.1 x) (iterar p.2 x))
noncomputable def maximo (x t : ℕ) := (pares t).sup (valor x)
noncomputable def fecha (x t K : ℕ) := t+(maximo x t+1-K)

theorem mem : (i,j)∈pares t ↔ i<j ∧ j≤t := by
  simp only [pares,mem_filter,mem_product,mem_range]
  omega

theorem paridad : Igual (bits x) i j n ↔ iterar i x ≡ iterar j x [MOD 2^n] := by
  rw [←CodexBDosBloquesDeParidad.criterio]
  unfold Igual bits CodexBDosBloquesDeParidad.Iguales
  simp only [sumar]

theorem lee (l : t≤K) :
    cuenta (bits x) K N≤t ↔ N<t ∨
       ∃ i j, i<j ∧ j≤t ∧ iterar i x ≡ iterar j x [MOD 2^(N+K-t)] := by
  rw [completa l]
  simp only [paridad]

theorem repetidos (l : t≤K) (h : ¬Distintos x t) (N : ℕ) : cuenta (bits x) K N≤t := by
  unfold Distintos at h
  push Not at h
  obtain ⟨i,j,a,b,g⟩ := h
  exact (lee l).mpr (.inr ⟨i,j,a,b,by rw [g]⟩)

theorem valoracion (p : Distintos x t) (a : i<j) (b : j≤t) :
    iterar i x ≡ iterar j x [MOD 2^n] ↔ n≤valor x (i,j) := by
  rw [distancia,Nat.pow_dvd_iff_le_padicValNat (by decide)
    (Nat.dist_pos_of_ne (p i j a b)).ne']
  rfl

theorem par (l : 0<t) (x : ℕ) :
    ∃ i j, i<j ∧ j≤t ∧ maximo x t=valor x (i,j) := by
  have h : (pares t).Nonempty := ⟨(0,1),mem.mpr ⟨by decide,l⟩⟩
  obtain ⟨⟨i,j⟩,a,b⟩ := exists_mem_eq_sup _ h (valor x)
  exact ⟨i,j,(mem.mp a).1,(mem.mp a).2,b⟩

theorem medida (p : Distintos x t) (c : 0<t) :
    (∃ i j, i<j ∧ j≤t ∧ iterar i x ≡ iterar j x [MOD 2^n]) ↔ n≤maximo x t := by
  constructor
  · rintro ⟨i,j,a,b,g⟩
    exact ((valoracion p a b).mp g).trans (le_sup (mem.mpr ⟨a,b⟩))
  intro g
  obtain ⟨i,j,a,b,v⟩ := par c x
  rw [v] at g
  exact ⟨i,j,a,b,(valoracion p a b).mpr g⟩

theorem exacto (p : Distintos x t) (c : 0<t) (l : t≤K) :
    cuenta (bits x) K N≤t ↔ N<fecha x t K := by
  rw [lee l,medida p c,fecha]
  omega

theorem general (c : 0<t) (l : t≤K) :
    t<cuenta (bits x) K N ↔ Distintos x t ∧ fecha x t K≤N := by
  by_cases g : Distintos x t
  · have h := exacto (N:=N) g c l
    exact ⟨fun a=>⟨g,by omega⟩,fun a=>by omega⟩
  exact ⟨fun a=>False.elim (a.not_ge (repetidos l g N)),fun a=>False.elim (g a.1)⟩

theorem mismo_ancho (c : 0<t) :
    t<cuenta (bits x) t N ↔ Distintos x t ∧ t≤N ∧ maximo x t<N := by
  rw [general c le_rfl,fecha]
  exact and_congr_right (fun _=>by omega)

end CodexBElRelojDeLasParidades
#print axioms CodexBElRelojDeLasParidades.paridad
#print axioms CodexBElRelojDeLasParidades.lee
#print axioms CodexBElRelojDeLasParidades.repetidos
#print axioms CodexBElRelojDeLasParidades.valoracion
#print axioms CodexBElRelojDeLasParidades.medida
#print axioms CodexBElRelojDeLasParidades.exacto
#print axioms CodexBElRelojDeLasParidades.general
#print axioms CodexBElRelojDeLasParidades.mismo_ancho

