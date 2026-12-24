import CodexBAvocetasLaClaveDeUnCambio

/- Codex B · R965 · Avocetas. Por cada comparación rota hay a lo sumo 810 claves. Esto basta para trasladar la cota de los dos bits al tablero pequeño sin hipótesis de incidencia. -/
namespace CodexBAvocetasOchocientasDiezClaves
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasSeisRestosYUnaVuelta (indice lee codigo)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno impar_D)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z r n D P k w i j e a b M : ℕ} {f : Fila}
open CodexBAvocetasLasComparacionesRotas (rotas limpio rota todos par)
open CodexBAvocetasElRastroDeUnFallo (Toca origen)
open CodexBAvocetasCuatroPasosDelIndice (toca)
open CodexBAvocetasLaClaveDeUnCambio (Clave claves explica existe misma)
open CodexBAvocetasLaRespuestaMinoritaria (otros minoria)
open CodexBAvocetasAmbosBitsExigenMuchasColumnas (difiere cantidad)
open CodexBAvocetasPreguntas (marca conserva)
open IgualdadIdentitaria (Collatz)
theorem compara (u : Respeta f) (w : ℕ) :
    (ajenos (3^(w+2)) f).card≤810*(rotas (3^(w+4)) f).card := by
  classical
  have h : ∀ x∈ajenos (3^(w+2)) f, ∃ c∈claves w f, explica w x c :=
    fun _ t=>existe u t
  choose! d p q using h
  have l : (ajenos (3^(w+2)) f).card≤(claves w f).card := by
    apply card_le_card_of_injOn d
    · exact fun x a=>p x a
    intro x a y b e
    exact misma (p x a) (q x a) (by rw [e];exact q y b)
  simpa only [claves,card_product,card_range,←mul_assoc,show 27*6*5=810 by decide] using l

theorem pocos (u : Respeta f) (w : ℕ) :
    ∃ r, (otros (3^(w+2)) f r).card≤10530*(w+1)*(rotas (3^(w+4)) f).card := by
  obtain ⟨r,t⟩ := minoria u (w+1)
  refine ⟨r,t.trans ?_⟩
  have h := Nat.mul_le_mul_left (13*(w+1)) (compara u w)
  exact h.trans_eq (by ring)

theorem siempre (g : ¬Collatz) (K : ℕ) :
    ∃ H, ∀ w≥H, K^5*(3^w)^4<(rotas (3^w) (marca 1)).card^5 := by
  obtain ⟨a,p,t⟩ := difiere g
  obtain ⟨L,l⟩ := cantidad (N:=fun w=>(rotas (3^(w+4)) (marca 1)).card)
    (pocos (conserva 1)) (conserva 1) p t 4 K
  refine ⟨L+4,fun w v=>?_⟩
  have r := l (w-4) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4≤w)] at r

end CodexBAvocetasOchocientasDiezClaves
#print axioms CodexBAvocetasOchocientasDiezClaves.compara
#print axioms CodexBAvocetasOchocientasDiezClaves.pocos
#print axioms CodexBAvocetasOchocientasDiezClaves.siempre
