import CodexBAvocetasLaTablaDeLasAusencias

/- Codex B · R1040 · Avocetas. Insertar un impar en un tramo de pares permite fijar la llegada de toda una racha en el peso siguiente. Se calcula la posición módulo el orden de dos. -/
namespace CodexBAvocetasUnImparEnLaPosicionElegida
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

theorem impar_final (q : Paso W x 1 y) : 2*y≡3*x+1 [MOD 3^(W+1)] := by
  rw [non] at q
  rcases q with a|a
  · rw [a]
  rw [a,pow_succ',show 3*(x+3^W)+1=3*x+1+3*3^W by omega]
  exact Nat.add_mod_right _ _

theorem inserta (g : Racha d W x L) (r : ℕ) :
    ∃ z, Racha (d+r+1) (W+1) z L ∧ 2^(r+1)*z≡3*x+2^r [MOD 3^(W+1)] := by
  obtain ⟨y,h,e⟩ := tira g r
  obtain ⟨z,p⟩ := elige W y (le_refl 1)
  have q := (impar_final p).mul_left (2^r)
  have b := e.mul_left' 3
  rw [←pow_succ'] at b
  rw [←mul_assoc,←pow_succ,mul_add,mul_one,mul_left_comm (2^r) 3] at q
  exact ⟨z,anade h p,q.trans (b.add_right _)⟩

theorem unidad_doble (p : y%3≠0) (n : ℕ) : 2^n*y%3≠0 := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ',mul_assoc];omega

theorem exponente (g : x<3^W) (p : y%3≠0) (n : ℕ) :
    ∃ r<largo W, 3*x+2^r≡2^n*y [MOD 3^(W+1)] := by
  let c := 2^n*y+3^(W+1)-3*x
  have b : 3*x+c=2^n*y+3^(W+1) := by unfold c;rw [pow_succ];omega
  have t : c%3≠0 := by
    have := unidad_doble p n
    rw [pow_succ] at b
    omega
  obtain ⟨r,u,s⟩ := potencia t W
  refine ⟨r,u,(s.add_left (3*x)).trans ?_⟩
  rw [b]
  exact Nat.add_mod_right _ _

end CodexBAvocetasUnImparEnLaPosicionElegida
#print axioms CodexBAvocetasUnImparEnLaPosicionElegida.impar_final
#print axioms CodexBAvocetasUnImparEnLaPosicionElegida.inserta
#print axioms CodexBAvocetasUnImparEnLaPosicionElegida.unidad_doble
#print axioms CodexBAvocetasUnImparEnLaPosicionElegida.exponente
