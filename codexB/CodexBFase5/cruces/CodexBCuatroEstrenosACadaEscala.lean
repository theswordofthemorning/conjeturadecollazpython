import CodexBLasCuatroCopiasDeLaTira

/- Codex B · R387. En n, n+2, n+4 y n+6 cada una de las copias es la primera a su ancho. Las cuatro caben en una franja de siete. -/
namespace CodexBCuatroEstrenosACadaEscala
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 3800000

theorem inicial (g : Vale n) (v : n≤k) (l : i<j) (h : j<n)
    (e : Igual (tira n) i j k) : False := by
  have b := g.1
  have t : j+k≤n+2 := le_of_not_gt (fun a=>antes g e l h a)
  have w := e (4-j) (by omega)
  rw [show j+(4-j)=4 by omega] at w
  unfold tira at w
  have f : i+(4-j)=2 ∨ i+(4-j)=3 := by omega
  rcases f with r|r <;> rw [r] at w <;> split_ifs at w <;> omega

theorem central (g : Vale n) (v : n≤k) (l : i<j) (h : n ≤ i) (q : j≤n+3)
    (e : Igual (tira n) i j k) : False := by
  have b := g.1
  have c := g.2
  have w := e (n+2-i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i≤n+2)] at w
  obtain ⟨r,u⟩ := Nat.exists_eq_add_of_le (by omega : n+2≤j+(n+2-i))
  have f : 1≤r := by omega
  have y : r≤3 := by omega
  rw [u] at w
  unfold tira at w
  interval_cases r <;> split_ifs at w <;> omega

theorem descarta (g : Vale n)
    (v : k=n ∨ k=n+2 ∨ k=n+4 ∨ k=n+6)
    (l : i<j) (h : j<k) (e : Igual (tira n) i j k) : False := by
  have b := g.1
  by_cases q : j<n
  · exact inicial g (by omega) l q e
  by_cases r : n+3<j
  · have t := (traslado g (CodexBPrimerasPosicionesDeUnTexto.simetrica e)
      (by omega : j≤2*n+5) (by omega)).mp (.inr rfl)
    omega
  by_cases w : n ≤ i
  · exact central g (by omega) l w (by omega) e
  have t : i+k≤n+2 := le_of_not_gt (fun y=>w (dentro g e l (by omega) y))
  have u : i=0 := by omega
  have c := g.2
  have f := e 0 (by omega)
  rw [u,add_zero,add_zero] at f
  have s : j=n ∨ j=n+1 := by omega
  rcases s with rfl|rfl <;> unfold tira at f <;> split_ifs at f <;> omega

theorem cuatro (g : Vale n) :
    PrimeraEn (tira n) n 2 n ∧ PrimeraEn (tira n) (n+2) 0 (n+2) ∧
    PrimeraEn (tira n) (n+4) n (n+4) ∧ PrimeraEn (tira n) (n+6) 0 (n+6) := by
  have t := g.1
  exact ⟨⟨by omega,le_rfl,primera g,fun _ _=>descarta g (by omega)⟩,
    ⟨by omega,le_rfl,segunda g,fun _ _=>descarta g (by omega)⟩,
    ⟨by omega,le_rfl,tercera g,fun _ _=>descarta g (by omega)⟩,
    ⟨by omega,le_rfl,cuarta g,fun _ _=>descarta g (by omega)⟩⟩

end CodexBCuatroEstrenosACadaEscala
#print axioms CodexBCuatroEstrenosACadaEscala.inicial
#print axioms CodexBCuatroEstrenosACadaEscala.central
#print axioms CodexBCuatroEstrenosACadaEscala.descarta
#print axioms CodexBCuatroEstrenosACadaEscala.cuatro
