import CodexBBrechaDelMapa

/- Codex B · Dos escalas de suelo. Los cuatro índices son aproximantes
   consecutivos, pero sólo se usan el determinante y tres desigualdades.
   El segundo suelo se mantiene como hipótesis en las aplicaciones. -/
namespace CodexBDosUmbrales
open CodexBLogaritmosDelMapa (dos tres)
open CodexBCosteDelUno (angulo)
open CodexBBrechaDelMapa (Brecha certifica)
variable {D : ℕ}
set_option maxHeartbeats 2500000

theorem laboratorio (p : D≤565) : Brecha 589824 D := by
  have g : (D:ℝ)≤565 := by exact_mod_cast p
  apply certifica (A:=485) (P:=306) (B:=1054) (Q:=665)
    (by decide +kernel) (by omega)
  all_goals
    unfold angulo
    push_cast
    linarith only [dos.1,dos.2,tres.1,tres.2,g]

theorem grande (p : D≤57104163801) : Brecha (2^71) D := by
  have g : (D:ℝ)≤57104163801 := by exact_mod_cast p
  apply certifica (A:=10439860591) (P:=6586818670) (B:=103768467013) (Q:=65470613321)
    (by decide +kernel) (by omega)
  all_goals
    unfold angulo
    push_cast
    linarith only [dos.1,dos.2,tres.1,tres.2,g]

end CodexBDosUmbrales
#print axioms CodexBDosUmbrales.laboratorio
#print axioms CodexBDosUmbrales.grande
