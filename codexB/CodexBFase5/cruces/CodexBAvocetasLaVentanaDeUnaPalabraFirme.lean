import CodexBAvocetasCuantasPalabrasNuncaPierden

/- Codex B · R1303 · Avocetas. La diagonal basta para encerrar una copia junto al centro de su salida. -/
namespace CodexBAvocetasLaVentanaDeUnaPalabraFirme
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElAhorroDelPrimerImpar (bajo)
open CodexBAvocetasLaVentanaDeLasCopias (centro indice cerca)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa corta)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico alcanza)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (aqui salidas)
open CodexBAvocetasLasSalidasDeMaximoLimitado (suaves cantidad)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasSepararDosPalabrasDeParidades (parte separa todos)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma vuelve inicial ultimo conjunto)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElMenorCocienteDeUnRecorrido (corta_minimo)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme giro gira regresa_giro peso_giro)
open CodexBAvocetasCuantasPalabrasNuncaPierden (firmes firma muchos)

theorem resiste (a : Firme d i) : Resiste d i := by
  intro n l
  have t := (iguales (i:=i+2^d*3) (j:=i)
    (by rw [Nat.ModEq,Nat.add_mul_mod_self_left] : i+2^d*3≡i [MOD 2^d]) l).1
  have b := Nat.mul_le_mul (a n l) (by omega : 2^d≤ i+2^d*3)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^n)
  rw [identidad,t]
  exact b.trans (Nat.le_add_right _ _)

theorem copia (a : i∈firmes d w) : Firma d i w (iterar d i) ∧ Resiste d i := by
  obtain ⟨h,t,v⟩ := (firma ..).mp a
  exact ⟨⟨h,t,rfl⟩,resiste v⟩

noncomputable def buenas (d w L : ℕ) :=
  (firmes d w).filter fun i=>pico d w (iterar d i)≤2^L*3^w

theorem cubre (p : 0<w) (d L : ℕ) :
    buenas d w L⊆(suaves d w L ×ˢ range w).image (fun z=>centro d w z.1-z.2) := by
  intro i h
  obtain ⟨v,t⟩ := mem_filter.mp h
  obtain ⟨f,b⟩ := copia v
  obtain ⟨c,e⟩ := cerca f b p
  refine mem_image.mpr ⟨(iterar d i,centro d w (iterar d i)-i),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨(aqui ..).mpr ⟨i,f⟩,t⟩
  · apply mem_range.mpr
    dsimp
    omega
  dsimp
  omega

theorem caben (p : 0<w) (d L : ℕ) :
    (buenas d w L).card≤w*(records (d+2*L)).card := by
  have b := (card_le_card (cubre p d L)).trans card_image_le
  rw [card_product,card_range,mul_comm] at b
  exact b.trans (Nat.mul_le_mul_left _ (cantidad p d L))

end CodexBAvocetasLaVentanaDeUnaPalabraFirme
#print axioms CodexBAvocetasLaVentanaDeUnaPalabraFirme.resiste
#print axioms CodexBAvocetasLaVentanaDeUnaPalabraFirme.copia
#print axioms CodexBAvocetasLaVentanaDeUnaPalabraFirme.cubre
#print axioms CodexBAvocetasLaVentanaDeUnaPalabraFirme.caben
