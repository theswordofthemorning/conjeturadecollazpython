/- Ocho implicaciones desde el piso de la órbita y la distancia de un giro.
   Cada fila usa vecinos con determinante uno y aritmética exacta. -/
import PeriodoGiro
namespace Camaleonas

set_option maxHeartbeats 400000 in
theorem escala_57 : EscalaGiro 57 500 := by
  apply certificar_escala (a:=38) (b:=10^18) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=137574877655837879) (b:=86800083657021199)
    (c:=9881527843552324) (d:=6234549927241963) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_56 : EscalaGiro 56 730 := by
  apply certificar_escala (a:=74) (b:=10^18) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=68404182750971611) (b:=43158234166327458)
    (c:=9881527843552324) (d:=6234549927241963) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_53 : EscalaGiro 53 1280 := by
  apply certificar_escala (a:=21) (b:=10^17) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=8348503535763010) (b:=5267319278509397)
    (c:=766512153894657) (d:=483615324366283) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_49 : EscalaGiro 49 6000 := by
  apply certificar_escala (a:=42) (b:=10^16) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=517121682660006) (b:=326267455807135)
    (c:=83130157078217) (d:=52449289519716) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_46 : EscalaGiro 46 10240 := by
  apply certificar_escala (a:=12) (b:=10^15) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=18340740190704) (b:=11571718688839)
    (c:=64789416887513) (d:=40877570830877) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_44 : EscalaGiro 44 24000 := by
  apply certificar_escala (a:=65) (b:=10^15) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=8573543875303) (b:=5409303924479)
    (c:=9767196315401) (d:=6162414764360) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_42 : EscalaGiro 42 69000 := by
  apply certificar_escala (a:=54) (b:=10^14) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=3798934114911) (b:=2396860564955)
    (c:=1193652440098) (d:=753110839881) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

set_option maxHeartbeats 400000 in
theorem escala_37 : EscalaGiro 37 220000 := by
  apply certificar_escala (a:=55) (b:=10^13) (by decide) (by decide) (by decide +kernel)
  intro n q hn hp
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  apply le_trans _ (vecino_inferior (a:=114208327604) (b:=72057431991)
    (c:=103768467013) (d:=65470613321) (by decide) (by decide) (by omega) hp ?_ ?_)
  all_goals unfold brechaCiclo; norm_num; linarith

#print axioms escala_57
#print axioms escala_56
#print axioms escala_53
#print axioms escala_49
#print axioms escala_46
#print axioms escala_44
#print axioms escala_42
#print axioms escala_37
end Camaleonas
