import CodexBCuatroEstrenosACadaEscala

/- Codex B · R388. Las cuatro parejas son aparentes. Tras ampliar por L, su franja mide 7L y la separación entre estrenos es siempre 2L. -/
namespace CodexBCuatroAlarmasEnSietePasos
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBDosCortesEnLaTiraDeCuatro (tira Vale binaria marcas traslado dentro antes)
open CodexBLasCuatroCopiasDeLaTira (primera segunda tercera cuarta)
open CodexBCuatroEstrenosACadaEscala (cuatro)
open Finset Classical
open CodexBElSiguienteSegundoIndice (otra)
open CodexBCuantasParejasTomaUnaSemilla (primer posicion)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 3350000

def ancho (n L : ℕ) := (2*n+9)*L

def Cuatro (x n L : ℕ) :=
  Primera x (n*L) (2*L) (n*L) ∧ Primera x ((n+2)*L) 0 ((n+2)*L) ∧
  Primera x ((n+4)*L) (n*L) ((n+4)*L) ∧ Primera x ((n+6)*L) 0 ((n+6)*L) ∧
  iterar 0 x≠iterar ((n+6)*L) x

theorem primera_en (m : Marca L d c) (e : Dibuja x L H c s)
    (r : PrimeraEn s j i j) (h : j*L≤H) : Primera x (j*L) (i*L) (j*L) := by
  have l := r.1
  have y := m.largo
  have o : 0<L := by omega
  have w : L≤j*L := Nat.le_mul_of_pos_left L (by omega)
  apply (escala m e w h).mpr
  rw [Nat.mul_div_cancel _ o]
  exact ⟨i,j,r,rfl,rfl⟩

theorem salida (g : Vale n) : tira n (2*n+8)≠tira n (n+6+(2*n+8)) := by
  have a := g.1
  have t : n=4*(n/4)+1 := by have := g.2;omega
  generalize n/4=w at t
  have u : 2*n+8=4*(2*w+2)+2 := by omega
  have v : n+6+(2*n+8)=4*(3*w+4)+1 := by omega
  unfold tira
  rw [ite_eq_right (by omega : ¬2*n+8<n+2),
    ite_eq_right (by omega : ¬2*n+8<2*n+8),
    ite_eq_right (by omega : ¬n+6+(2*n+8)<n+2),
    ite_eq_right (by omega : ¬n+6+(2*n+8)<2*n+8)]
  rw [v,u,Nat.mul_add_mod,Nat.mul_add_mod]
  decide

theorem cuatro_en (g : Vale n) (m : Marca L d c) (e : Dibuja x L (ancho n L) c (tira n)) :
    Cuatro x n L := by
  have y := m.largo
  have p : 0<L := by omega
  obtain ⟨a,b,f,h⟩ := cuatro g
  have u := primera_en m e a (Nat.mul_le_mul_right _ (by omega : n≤2*n+9))
  have v := primera_en m e b (Nat.mul_le_mul_right _ (by omega : n+2≤2*n+9))
  have w := primera_en m e f (Nat.mul_le_mul_right _ (by omega : n+4≤2*n+9))
  have q := primera_en m e h (Nat.mul_le_mul_right _ (by omega : n+6≤2*n+9))
  rw [zero_mul] at v q
  refine ⟨u,v,w,q,?_⟩
  intro z
  let K := ancho n L
  have l : L≤K := Nat.le_mul_of_pos_left L (by omega : 0<2*n+9)
  have r : (n+6)*L≤K := Nat.mul_le_mul_right _ (by omega : n+6≤2*n+9)
  have t := (CodexBElInicioDeCadaCambio.permanece q r).mpr
    (by unfold Coincide;rw [z])
  have b₀ := CodexBAmpliarTodasLasPrimerasParejas.baja_par m l
    ((CodexBElZoomHastaCualquierCorte.coincide_texto e le_rfl).mp (texto.mpr t))
  simp only [K,ancho,Nat.mul_div_cancel _ p,Nat.zero_div] at b₀
  have := b₀.2.2.1 (2*n+8) (by omega)
  rw [zero_add] at this
  exact salida g this

end CodexBCuatroAlarmasEnSietePasos
#print axioms CodexBCuatroAlarmasEnSietePasos.primera_en
#print axioms CodexBCuatroAlarmasEnSietePasos.salida
#print axioms CodexBCuatroAlarmasEnSietePasos.cuatro_en
