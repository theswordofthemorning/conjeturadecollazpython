import CodexBAvocetasSeisDieciochoYCincuentaYCuatro

/- Codex B · R801 · Avocetas. Para cada uno de los 108 pares de residuos iniciales hay un único residuo final. Basta una fila de dieciocho números y seis rotaciones. -/
namespace CodexBAvocetasCientoOchoSemillas
open CodexBAvocetasLasTresTandasDePares (tiempo)
open CodexBAvocetasIndiceDeLaTerceraFamilia
open CodexBAvocetasSeisDieciochoYCincuentaYCuatro (residuos)
open CodexBAvocetasCuentaDeUnaFibra (grupo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def giro (a : ℕ) := [0,10,6,4,12,16][a]?.getD 0
def ultimo (a b : ℕ) := [0,22,6,34,48,10,18,4,24,16,12,46,36,40,42,52,30,28][(b+giro a)%18]?.getD 0

set_option maxHeartbeats 4800000 in
theorem tabla : ∀ a<6, ∀ b<18, ∀ c<54, Activa a b c ↔ c=ultimo a b := by decide +kernel

theorem cotas : ∀ a<6, ∀ b<18, ultimo a b<54 ∧ tiempo a b (ultimo a b)+2≤78 := by
  decide +kernel

theorem fin (a b c : ℕ) : Activa a b c ↔ c%54=ultimo (a%6) (b%18) := by
  rw [residuos]
  exact tabla _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem semilla {a b : ℕ} (l : a<6) (h : b<18) :
    let c := ultimo a b
    0 < indice a b c ∧ indice a b c∈grupo (tiempo a b c) 2 152 ∧ tiempo a b c+2≤78 := by
  obtain ⟨v,t⟩ := cotas a l b h
  obtain ⟨p,e⟩ := valido ((tabla a l b h _ v).mpr rfl)
  exact ⟨p,e,t⟩

theorem extremos : ultimo 5 17=52 ∧ tiempo 5 17 (ultimo 5 17)+2=78 ∧
    Fintype.card (Fin 6 × Fin 18)=108 := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  decide +kernel

end CodexBAvocetasCientoOchoSemillas
#print axioms CodexBAvocetasCientoOchoSemillas.tabla
#print axioms CodexBAvocetasCientoOchoSemillas.cotas
#print axioms CodexBAvocetasCientoOchoSemillas.fin
#print axioms CodexBAvocetasCientoOchoSemillas.semilla
#print axioms CodexBAvocetasCientoOchoSemillas.extremos
