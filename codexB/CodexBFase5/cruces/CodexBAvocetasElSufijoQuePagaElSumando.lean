import CodexBAvocetasLaBaseHastaElPisoOchentaYUno

/- Codex B · R1400 · Avocetas. En cualquier trayectoria un sufijo de multiplicador al menos uno acota el valor de la salida. -/
namespace CodexBAvocetasElSufijoQuePagaElSumando
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (ultimo par impar_ultimo)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos misma_fecha)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (uniforme)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona)

structure Paga (k x j z : ℕ) : Prop where
  tiempo : j≤k
  salida : iterar j z=iterar k x
  largo : j=k → z=x
  firme : 2^j≤3^peso j z
  coste : 2^j*(3*iterar k x)≤3^peso j z*(3*x+peso k x)

theorem ajusta (l : j≤k) (e : iterar j z=iterar k x) (i : j=k → z=x)
    (a : 2^j*(3*iterar k x)≤3^peso j z*(3*x+peso k x)) :
    ∃u v, Paga k x u v := by
  rcases le_or_gt (2^j) (3^peso j z) with r|r
  · exact ⟨j,z,l,e,i,r,a⟩
  have b := a.trans (Nat.mul_le_mul_right _ r.le)
  have g := Nat.le_of_mul_le_mul_left b (by positivity)
  exact ⟨0,iterar k x,Nat.zero_le _,by rw [iterar],fun h=>by rw [←h,iterar],
    by simp [peso],by simpa only [peso,pow_zero,one_mul] using g⟩

theorem alarga (a : Paga k x j z) :
    2^(j+1)*(3*iterar (k+1) x)≤3^peso (j+1) z*(3*x+peso (k+1) x) := by
  have t := a.coste
  have r := a.firme
  rw [ultimo,pow_succ,mul_assoc,mul_left_comm 2 3,
    CodexBAvocetasLaFirmaDelSufijo.partes,
    CodexBAvocetasLaFirmaDelSufijo.partes k x,a.salida]
  rcases Nat.mod_two_eq_zero_or_one (iterar k x) with h|h
  · rwa [h,add_zero,add_zero,par h]
  rw [h,impar_ultimo h,pow_succ]
  calc
    _ = 3*(2^j*(3*iterar k x)+2^j) := by ring
    _ ≤ 3*(3^peso j z*(3*x+peso k x)+3^peso j z) := by omega
    _ = _ := by ring

theorem sufijo (k x : ℕ) : ∃j z, Paga k x j z := by
  induction k with
  | zero =>
    exact ⟨0,x,le_rfl,rfl,fun _=>rfl,by simp [peso],by simp [peso,iterar]⟩
  | succ k ih =>
    obtain ⟨j,z,a⟩ := ih
    exact ajusta (Nat.succ_le_succ a.tiempo) (by rw [ultimo,ultimo,a.salida])
      (fun h=>a.largo (by omega)) (alarga a)

end CodexBAvocetasElSufijoQuePagaElSumando
#print axioms CodexBAvocetasElSufijoQuePagaElSumando.ajusta
#print axioms CodexBAvocetasElSufijoQuePagaElSumando.alarga
#print axioms CodexBAvocetasElSufijoQuePagaElSumando.sufijo
