import CodexBDistanciaEntreDosRachas

/- Codex B · R306. En el último enlace antes de una cola ambigua
   se cancela el término común. Sólo quedan 15 y 312. -/
namespace CodexBLaUltimaCifraDistintaDeTres
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBCincoLetras (tabla inicio fin pos)
open CodexBOchoFilas (origen concreta avanza)
open CodexBDistanciaEntreDosRachas (toma)
open CodexBRelojDeLosTres (reloj)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y a n i j k r L P : ℕ} {d : ℤ}
set_option maxHeartbeats 2700000

def salto (a : ℕ) := if a=1 then 3 else 0
def termino (a : ℕ) : ℤ := if a=1 then 312 else 15
def ancho (a r : ℕ) := salto a+1+5*r/2
def Borde (x y a : ℕ) := cifra x=a ∧ cifra y=a ∧ a<3 ∧ U x%9=2 ∧ U y%9=8

theorem cambia (p : Sitio x) (q : Sitio y) (h : Borde x y a) :
    (a=1 ∧ largo x=4 ∧ largo y=4 ∧
      (29:ℤ)*(y-x)-312=48*(3*(D (U y):ℤ)-D (U x))) ∨
    (a≠1 ∧ largo x=2 ∧ largo y=1 ∧
      (29:ℤ)*(y-x)-15=6*((D (U y):ℤ)-2*D (U x))) := by
  have s := (tamano (sitio p)).2.2
  have t := (tamano (sitio q)).2.2
  obtain ⟨f,k,rfl⟩ := (show ∃ f k, x = inicio f k from ⟨_,_,origen p⟩)
  obtain ⟨g,j,rfl⟩ := (show ∃ g j, y = inicio g j from ⟨_,_,origen q⟩)
  unfold Borde cifra at h
  rw [(concreta f k).2.1,(concreta g j).2.1] at h
  rw [largo,largo,(concreta f k).1,(concreta g j).1]
  rw [(avanza f k).1] at h s ⊢
  rw [(avanza g j).1] at h t ⊢
  cases f <;> cases g <;> simp [tabla,inicio,fin,pos] at h ⊢ <;> try omega
  all_goals
    simp [tabla,fin] at s t
    omega

theorem plazo (p : Sitio x) (q : Sitio y) (h : Borde x y a)
    (u : Racha (U x) r) (v : Racha (U y) r) :
    tiempo y (r+1)=ancho a r ∧ tiempo y (r+1)≤tiempo x (r+1) := by
  rw [tiempo,tiempo,(reloj (sitio p) u).1,(reloj (sitio q) v).1]
  unfold ancho salto costo
  rw [h.2.2.2.1,h.2.2.2.2]
  rcases cambia p q h with ⟨l,s,t,_⟩|⟨l,s,t,_⟩ <;> simp [l,s,t] <;> omega

theorem correccion (p : Sitio x) (q : Sitio y) (h : Borde x y a)
    (u : Racha (U x) r) (v : Racha (U y) r) :
    (2:ℤ)^ancho a r ∣ 29*((y:ℤ)-x)-termino a := by
  have c := toma (sitio p) u
  have e := toma (sitio q) v
  unfold ancho salto termino
  rcases cambia p q h with ⟨l,_,_,t⟩|⟨l,_,_,t⟩
  · rw [ite_eq_left l,ite_eq_left l,t,pow_add]
    exact mul_dvd_mul (by decide) (dvd_sub (dvd_mul_of_dvd_right e _) c)
  rw [ite_eq_right l,ite_eq_right l,t,pow_add]
  exact mul_dvd_mul (by decide) (dvd_sub e (dvd_mul_of_dvd_right c _))

end CodexBLaUltimaCifraDistintaDeTres
#print axioms CodexBLaUltimaCifraDistintaDeTres.cambia
#print axioms CodexBLaUltimaCifraDistintaDeTres.plazo
#print axioms CodexBLaUltimaCifraDistintaDeTres.correccion
