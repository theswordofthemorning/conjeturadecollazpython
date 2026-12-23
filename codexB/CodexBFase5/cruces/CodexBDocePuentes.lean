import CodexBCancelaLaSubida

/- Codex B · R206. Para comparar dos enteros por igualdad
   identitaria bastan los puentes que nacen en las doce clases
   de altos. Una casilla residual conserva su parámetro libre. -/
namespace CodexBDocePuentes
open CodexBAntesDeDosImpares (sigue valor toma identifica)
open CodexBVallesYAltos (Sube Valle Alto minimo cumbre anterior)
open CodexBCancelaLaSubida (normal representante salvo_altos positivo cero fija idempotente)
open CodexBIdentidadEnCuatroFilas (imagen exacto llega todos)
open IgualdadIdentitaria (Identicos Collatz identicos_trans identicos_refl identicos_symm)
open Relation (ReflTransGen Join)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t k x y : ℕ}
set_option maxHeartbeats 1900000

def Puente (r s : ℕ) := ∃ k, Alto k ∧ normal k=r ∧ normal (sigue k)=s
abbrev Ruta := ReflTransGen Puente
def sitio (x : ℕ) := normal (toma x)

theorem extremos (h : Puente r s) : Valle r ∧ (s=0 ∨ Valle s) := by
  obtain ⟨k,g,rfl,rfl⟩ := h
  exact ⟨positivo (cumbre g) (.inl g.1),(representante _).2.1⟩

theorem conserva (h : Puente r s) : Identicos (valor r) (valor s) := by
  obtain ⟨k,g,rfl,rfl⟩ := h
  exact identicos_trans (identicos_symm (representante k).2.2)
    (identicos_trans (imagen k) (representante _).2.2)

theorem enlace (r : ℕ) : Ruta (normal r) (normal (sigue r)) := by
  by_cases h : Alto r
  · exact .single ⟨r,h,rfl,rfl⟩
  rw [salvo_altos h]

theorem recorre (r n : ℕ) : Ruta (normal r) (normal (sigue^[n] r)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (enlace _)

theorem transfiere (h : Ruta r s) : Identicos (valor r) (valor s) := by
  induction h with
  | refl => exact identicos_refl _
  | tail _ a ih => exact identicos_trans ih (conserva a)

theorem proyeccion (p : 0<x) : Identicos x (valor (sitio x)) :=
  identicos_trans (identifica p) (representante _).2.2

theorem finito_por_paso (p : 0<x) (q : 0<y) :
    Identicos x y ↔ Join Ruta (sitio x) (sitio y) := by
  constructor
  · intro h
    obtain ⟨i,j,e⟩ := (exacto p q).mp h
    exact ⟨_,recorre (toma x) i,by rw [e];exact recorre (toma y) j⟩
  rintro ⟨z,u,v⟩
  exact identicos_trans (identicos_trans (proyeccion p) (transfiere u))
    (identicos_symm (identicos_trans (proyeccion q) (transfiere v)))

theorem resuelve (r : ℕ) : Identicos (valor r) 1 ↔ Ruta (normal r) 0 := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := (llega r).mp h
    have t := recorre r n
    rwa [g,cero] at t
  intro h
  exact identicos_trans (representante r).2.2 (transfiere h)

theorem criterio : Collatz ↔ ∀ r, Valle r → Ruta r 0 := by
  rw [todos]
  constructor
  · intro h r p
    have a := (resuelve r).mp ((llega r).mpr (h r))
    rwa [fija p] at a
  intro h r
  apply (llega r).mp
  apply (resuelve r).mpr
  rcases (representante r).2.1 with e|v
  · rw [e]
  exact h _ v

theorem destino (h : Ruta r s) (v : Valle r) : s=0 ∨ Valle s := by
  rcases h.cases_tail with e|⟨_,_,a⟩
  · exact .inr (e.symm ▸ v)
  exact (extremos a).2

theorem induccion : Collatz ↔ ∀ r, Valle r → ∃ s<r, Ruta r s := by
  rw [criterio]
  constructor
  · exact fun h r p=>⟨0,minimo p,h r p⟩
  intro h r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro p
    obtain ⟨s,l,t⟩ := h r p
    rcases destino t p with e|v
    · rwa [e] at t
    exact t.trans (ih _ l v)

end CodexBDocePuentes
#print axioms CodexBDocePuentes.extremos
#print axioms CodexBDocePuentes.conserva
#print axioms CodexBDocePuentes.recorre
#print axioms CodexBDocePuentes.finito_por_paso
#print axioms CodexBDocePuentes.resuelve
#print axioms CodexBDocePuentes.criterio
#print axioms CodexBDocePuentes.induccion
