import CodexBAvocetasDeUnaRachaATodasLasUnidades

/- Codex B · R1042 · Avocetas. Tras completar el primer peso por encima del mínimo, bastan cuatro fechas más por cada peso adicional. La cota vale simultáneamente para todas las unidades. -/
namespace CodexBAvocetasCuatroPasosPorPesoAdicional
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)
open CodexBAvocetasUnaTandaComunDePares (iguala)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor conserva varios)
open CodexBAvocetasElLimiteDeLaPrimeraCopia (limiteComun vecinos tramo)
open CodexBAvocetasLasSieteFirmas (ceros)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasElTramoNoCruzaElCorte (proyecta)
open CodexBAvocetasYaNoNacenRachas (recorta)
open CodexBAvocetasElAlgoritmoDelMargen (racha lectura)
open CodexBAvocetasUnaAlturaParaElPesoMinimo (Hay bajos avanza reduce una decide_peso)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBVentanaTernaria (largo potencia periodo)
open CodexBAvocetasLaPrimeraRacha (Minimo positiva cotas hay anterior)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira recoge multiplica repite vuelta)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaTablaDeLasAusencias (coloca tabla calcula)
open CodexBAvocetasUnImparEnLaPosicionElegida (impar_final inserta exponente)
open CodexBAvocetasDeUnaRachaATodasLasUnidades (satura elige_pares antes)

theorem aumenta (v : 1≤W) (q : Semillas L W H) :
    Semillas L (W+1) (H+4) := by
  intro y p h
  obtain ⟨s,l,g⟩ := elige_pares p
  obtain ⟨x,u,m,b⟩ := antes v g
  have a := todas v q (by omega : H≤H+3-s) x m u
  obtain ⟨z,f⟩ := elige W x (le_refl 1)
  have e := (impar_final f).trans b
  rw [pow_succ' 2 s,mul_assoc] at e
  have r : 2^s*y≡z [MOD 3^(W+1)] :=
    e.symm.cancel_left_of_coprime ((show Nat.Coprime (3^(W+1)) 2 from
      by simpa using (dos_potencias (W+1) 1)))
  rw [show H+4=H+3-s+1+s by omega]
  exact coloca (anade a f) h r

theorem propaga (g : Racha d W x L) (j : ℕ) :
    Semillas L (W+1+j) (d+largo W+4*j) := by
  induction j with
  | zero => simpa using satura g le_rfl
  | succ j ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact aumenta (by omega) ih

theorem superiores (p : 1≤L) (h : Minimo L W) (t : W<w)
    (u : limiteComun W+largo W+4*(w-(W+1))≤d) :
    Semillas L w d := by
  obtain ⟨y,g⟩ := hay p h
  have a := propaga g (w-(W+1))
  rw [show W+1+(w-(W+1))=w by omega] at a
  exact todas (by omega) a u

end CodexBAvocetasCuatroPasosPorPesoAdicional
#print axioms CodexBAvocetasCuatroPasosPorPesoAdicional.aumenta
#print axioms CodexBAvocetasCuatroPasosPorPesoAdicional.propaga
#print axioms CodexBAvocetasCuatroPasosPorPesoAdicional.superiores
