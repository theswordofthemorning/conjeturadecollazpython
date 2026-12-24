import CodexBAvocetasLeerLaRachaEnElTablero

/- Codex B · R1029 · Avocetas. Para un largo fijo, de un solo tablero cubierto en tramos se obtiene otro sin huecos a distancia fija. Cada firma de peso alto se recupera con el mismo plazo tras la llegada. -/
namespace CodexBAvocetasUnTramoDaTodoElTablero
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Cuatro Juntas izq der)
open CodexBAvocetasDecision (tablero Cubre acierta lectura exacto)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u w x y z q m : ℕ} {v g : Cuatro}
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasCincoNivelesDeMargen (Imagen reproduce)
open CodexBAvocetasTransportarLosCuatroRelojes (columna normal llega mas aumenta conserva)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (ensaya vecina)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad)
open CodexBAvocetasDeUnaParejaATodoElPiso (sin_huecos)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes minimo techo)
open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel lee_nivel)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta reloj parejas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLeerLaRachaEnElTablero (lee dos menores retorna)

def Pequenios (W r : ℕ) := ∀ w, 1≤w → w≤W → nivel (3^w) r=true

theorem completo (c : Copia L (W+1) C) (b : Pequenios W r)
    (h : tablero 0 1 L (d+C) q=true) :
    tablero 0 1 0 d (max q r+d)=true := by
  apply (sin_huecos ..).mpr
  intro i p t
  have f : Firma d i (peso d i) (iterar d i) := ⟨t,rfl,rfl⟩
  have g : 1≤peso d i := by
    by_contra! z
    rw [show peso d i=0 by omega] at f
    have := nulo f
    omega
  by_cases a : peso d i≤W
  · have e := (lee_nivel ..).mp (b _ g a) _ (unidad f g) (limite f)
    exact mas (retorna f e) (by omega)
  exact mas (retorna f (lee h (c _ _ _ _ f (by omega)))) (by omega)

theorem de_uno (v : 1≤W) (s : Semillas L (W+1) H) (t : Semillas L (W+2) H)
    (c : Copia L (W+1) C) (e : H≤d+C) (h : tablero 0 1 L (d+C) q=true) :
    ∃ r, Pequenios W r ∧ tablero 0 1 0 d (max q r+d)=true := by
  obtain ⟨r,b⟩ := menores (dos h v s t e)
  exact ⟨r,b,completo c b h⟩

theorem fijo (v : 1≤W) (s : Semillas L (W+1) H) (t : Semillas L (W+2) H)
    (c : Copia L (W+1) C) :
    ∃ r, ∀ d q, H≤d+C → tablero 0 1 L (d+C) q=true →
      tablero 0 1 0 d (max q r+d)=true := by
  by_cases a : Resuelta (36*3^W)
  · obtain ⟨r,b⟩ := menores a
    exact ⟨r,fun _ _ _ l=>completo c b l⟩
  exact ⟨0,fun _ _ e l=>(a (dos l v s t e)).elim⟩

theorem cualquiera (L : ℕ) :
    ∃ C r, ∀ d q, tablero 0 1 L (d+C) q=true → tablero 0 1 0 d (max q r+d)=true := by
  obtain ⟨W,v,H,s,t⟩ := existen L
  obtain ⟨W,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : W≠0)
  obtain ⟨r,h⟩ := fijo (by omega : 1≤W) s t (techo (C:=H) (by omega) s (by omega))
  exact ⟨H,r,fun d q l=>h d q (by omega) l⟩

end CodexBAvocetasUnTramoDaTodoElTablero
#print axioms CodexBAvocetasUnTramoDaTodoElTablero.completo
#print axioms CodexBAvocetasUnTramoDaTodoElTablero.de_uno
#print axioms CodexBAvocetasUnTramoDaTodoElTablero.fijo
#print axioms CodexBAvocetasUnTramoDaTodoElTablero.cualquiera
