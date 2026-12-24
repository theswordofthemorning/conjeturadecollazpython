import CodexBAvocetasUnImparEnLaPosicionElegida

/- Codex B · R1041 · Avocetas. Una sola racha a peso W garantiza todas las llegadas permitidas a peso W más uno en cualquier altura con dos por tres elevado a W pasos adicionales. -/
namespace CodexBAvocetasDeUnaRachaATodasLasUnidades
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

theorem satura (g : Racha d W x L) (b : largo W≤n) :
    Semillas L (W+1) (d+n) := by
  intro y p a
  obtain ⟨r,v,q⟩ := exponente (cotas g).1 p n
  obtain ⟨z,t,m⟩ := inserta g r
  have h := m.trans q
  let s := n-(r+1)
  have e : n=r+1+s := by unfold s;omega
  rw [e,pow_add 2 (r+1) s,mul_assoc] at h
  rw [e,←add_assoc,←add_assoc]
  exact coloca t a (h.symm.cancel_left_of_coprime (dos_potencias _ _))

theorem elige_pares (p : y%3≠0) :
    ∃ s≤3, 2^(s+1)*y%9=4 ∨ 2^(s+1)*y%9=7 := by
  by_cases a : y%9=2 ∨ y%9=8
  · exact ⟨0,by omega,by norm_num;omega⟩
  by_cases b : y%9=1 ∨ y%9=4
  · exact ⟨1,by omega,by norm_num;omega⟩
  by_cases c : y%9=5
  · exact ⟨2,by omega,by norm_num;omega⟩
  have e : y%9=7 := by
    have q := Nat.mod_mod_of_dvd y (by decide : (3:ℕ)∣9)
    omega
  exact ⟨3,le_rfl,by norm_num;omega⟩

theorem antes (v : 1≤W) (p : y%9=4 ∨ y%9=7) :
    ∃ x, x<3^W ∧ x%3≠0 ∧ 3*x+1≡y [MOD 3^(W+1)] := by
  let x := (y/3)%3^W
  have l : x<3^W := Nat.mod_lt _ (by positivity)
  have e := (Nat.mod_modEq (y/3) (3^W))
  have g := e.of_dvd (show 3∣3^W from dvd_pow_self _ (by omega))
  change x%3=y/3%3 at g
  refine ⟨x,l,by omega,?_⟩
  have h := (e.mul_left' 3).add_right 1
  rwa [←pow_succ',show 3*(y/3)+1=y by omega] at h

end CodexBAvocetasDeUnaRachaATodasLasUnidades
#print axioms CodexBAvocetasDeUnaRachaATodasLasUnidades.satura
#print axioms CodexBAvocetasDeUnaRachaATodasLasUnidades.elige_pares
#print axioms CodexBAvocetasDeUnaRachaATodasLasUnidades.antes
