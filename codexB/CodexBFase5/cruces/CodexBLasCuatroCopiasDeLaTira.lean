import CodexBDosCortesEnLaTiraDeCuatro

/- Codex B · R386. Las cuatro igualdades que dan la cota exacta. -/
namespace CodexBLasCuatroCopiasDeLaTira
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 3800000

theorem modulos (g : Vale n) (k : ℕ) :
    ((2+k)%4=0 ↔ (n+k)%4=3) ∧
    (k%4=0 ↔ (n+2+k)%4=3) ∧
    ((n+k)%4=3 ↔ (n+4+k)%4=3) ∧
    (k%4=0 ↔ (n+6+k)%4=3) ∧
    (k%4=3 ↔ (n+6+k)%4=2) := by
  have t : k%4<4 := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod 2 k,Nat.add_mod n k,Nat.add_mod (n+2) k,Nat.add_mod (n+4) k,
    Nat.add_mod (n+6) k,Nat.add_mod n 2,Nat.add_mod n 4,Nat.add_mod n 6,g.2]
  interval_cases k%4 <;> decide

theorem primera (g : Vale n) : Igual (tira n) 2 n n := by
  intro k l
  have y := g.1
  have t := (modulos g k).1
  unfold tira
  by_cases h : k<2
  · have := g.2
    interval_cases k <;> split_ifs <;> omega
  rw [ite_eq_left (by omega : 2+k<n+2),ite_eq_right (by omega : ¬n+k<n+2),
    ite_eq_left (by omega : n+k<2*n+8)]
  simp only [t]

theorem segunda (g : Vale n) : Igual (tira n) 0 (n+2) (n+2) := by
  intro k l
  have t := (modulos g k).2.1
  rw [zero_add,tira,tira,ite_eq_left l,ite_eq_right (by omega : ¬n+2+k<n+2),
    ite_eq_left (by omega : n+2+k<2*n+8)]
  simp only [t]

theorem tercera (g : Vale n) : Igual (tira n) n (n+4) (n+4) := by
  intro k l
  have y := g.1
  have t := (modulos g k).2.2.1
  unfold tira
  by_cases h : k<2
  · have := g.2
    interval_cases k <;> split_ifs <;> omega
  rw [ite_eq_right (by omega : ¬n+k<n+2),ite_eq_left (by omega : n+k<2*n+8),
    ite_eq_right (by omega : ¬n+4+k<n+2),ite_eq_left (by omega : n+4+k<2*n+8)]
  simp only [t]

theorem cuarta (g : Vale n) : Igual (tira n) 0 (n+6) (n+6) := by
  intro k l
  obtain ⟨t,w⟩ := (modulos g k).2.2.2
  rw [zero_add,tira,tira,ite_eq_right (by omega : ¬n+6+k<n+2)]
  by_cases h : k<n+2
  · rw [ite_eq_left h,ite_eq_left (by omega : n+6+k<2*n+8)]
    simp only [t]
  rw [ite_eq_right h,ite_eq_left (by omega : k<2*n+8),
    ite_eq_right (by omega : ¬n+6+k<2*n+8)]
  simp only [w]

end CodexBLasCuatroCopiasDeLaTira
#print axioms CodexBLasCuatroCopiasDeLaTira.modulos
#print axioms CodexBLasCuatroCopiasDeLaTira.primera
#print axioms CodexBLasCuatroCopiasDeLaTira.segunda
#print axioms CodexBLasCuatroCopiasDeLaTira.tercera
#print axioms CodexBLasCuatroCopiasDeLaTira.cuarta
