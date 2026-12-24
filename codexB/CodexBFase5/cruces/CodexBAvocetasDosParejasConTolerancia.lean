import CodexBAvocetasOchocientasDiezClaves

/- Codex B · R966 · Avocetas. El tablero de una altura y parejas fijas admite cualquier constante por D elevado a cuatro quintos de fallos. Basta exigir la primera pareja. Prueba sin hipótesis externas de incidencia. -/
namespace CodexBAvocetasDosParejasConTolerancia
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasLasComparacionesRotas (rotas rota)
open CodexBAvocetasOchocientasDiezClaves (siempre)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasElAmarreHastaVeinteVecesD (criterio)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open IgualdadIdentitaria (Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z r w q K D : ℕ} {f : Fila} {P : ℕ → ℕ → ℕ → Bool}
def faltan (P : ℕ → ℕ → ℕ → Bool) (w q : ℕ) :=
  (Icc 1 (2*3^w)).filter fun x=>P (3^w) q x=false

def acepta (P : ℕ → ℕ → ℕ → Bool) (K w q : ℕ) :=
  decide ((faltan P w q).card^5≤K^5*(3^w)^4)

theorem contiene (u : Respeta f) (w q : ℕ) :
    rotas (3^w) f ⊆ faltan pareja w q := by
  intro x a
  obtain ⟨p,c,d⟩ := rota.mp a
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨p,c⟩,Bool.eq_false_iff.mpr ?_⟩
  exact fun h=>excluye u (w:=w) (x:=x) ⟨p,c,d⟩ q ((lectura ..).mp h)

theorem menos (w q : ℕ) : faltan pareja w q ⊆ faltan dos w q := by
  intro x t
  obtain ⟨a,b⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨a,by rw [dos,b];rfl⟩

theorem sin_fallos (h : tablero (3^w) q=true) (K : ℕ) : acepta dos K w q=true := by
  have t : faltan dos w q=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x a
    obtain ⟨b,c⟩ := mem_filter.mp a
    obtain ⟨p,l⟩ := mem_Icc.mp b
    exact Bool.false_ne_true (c.symm.trans ((dos_pisos ..).mp h _ p l))
  simp [acepta,t]

def Prueba (P : ℕ → ℕ → ℕ → Bool) (K : ℕ) :=
  ∀ H, ∃ w≥H, ∃ q, acepta P K w q=true

theorem necesarias (K : ℕ) : Collatz → Prueba dos K := by
  intro c H
  obtain ⟨w,p,q,a⟩ := criterio.mp c H
  exact ⟨w,p,q,sin_fallos a K⟩

theorem basta_una (h : Prueba dos K) : Prueba pareja K := by
  intro H
  obtain ⟨w,p,q,a⟩ := h H
  exact ⟨w,p,q,decide_eq_true ((Nat.pow_le_pow_left (card_le_card (menos w q)) _).trans
    (of_decide_eq_true a))⟩

theorem primera (K : ℕ) : Collatz ↔ Prueba pareja K := by
  refine ⟨fun c=>basta_una (necesarias K c),?_⟩
  intro h
  by_contra g
  obtain ⟨H,t⟩ := siempre g K
  obtain ⟨w,p,q,b⟩ := h H
  exact (t w p).not_ge ((Nat.pow_le_pow_left (card_le_card (contiene (conserva 1) w q)) _).trans
    (of_decide_eq_true b))

theorem dos_fijas (K : ℕ) : Collatz ↔ Prueba dos K :=
  ⟨necesarias K,fun h=>(primera K).mpr (basta_una h)⟩

end CodexBAvocetasDosParejasConTolerancia
#print axioms CodexBAvocetasDosParejasConTolerancia.contiene
#print axioms CodexBAvocetasDosParejasConTolerancia.menos
#print axioms CodexBAvocetasDosParejasConTolerancia.sin_fallos
#print axioms CodexBAvocetasDosParejasConTolerancia.necesarias
#print axioms CodexBAvocetasDosParejasConTolerancia.basta_una
#print axioms CodexBAvocetasDosParejasConTolerancia.primera
#print axioms CodexBAvocetasDosParejasConTolerancia.dos_fijas
