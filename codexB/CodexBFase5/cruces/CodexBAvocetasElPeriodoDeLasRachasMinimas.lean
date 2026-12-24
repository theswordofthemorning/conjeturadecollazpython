import CodexBAvocetasLaPrimeraRacha

/- Codex B · R1038 · Avocetas. En el menor peso las llegadas simplemente se dividen por dos módulo tres elevado al peso. Todo el conjunto vuelve al cabo del período de la unidad. -/
namespace CodexBAvocetasElPeriodoDeLasRachasMinimas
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

theorem multiplica (p : Paso W z 0 y) : 2*y≡z [MOD 3^W] := by
  rw [par] at p
  rcases p with rfl|a
  · rfl
  rw [a]
  exact Nat.add_mod_right _ _

theorem tira (h : Racha d W y L) (n : ℕ) :
    ∃ z, Racha (d+n) W z L ∧ 2^n*z≡y [MOD 3^W] := by
  induction n with
  | zero => exact ⟨y,h,by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨x,t,p⟩ := ih
    obtain ⟨z,r⟩ := elige W x (by decide : 0≤1)
    exact ⟨z,anade t r,by rw [pow_succ,mul_assoc];exact ((multiplica r).mul_left _).trans p⟩

theorem recoge (a : 1≤L) (h : Minimo L W) (l : limiteComun W≤d)
    (g : Racha (d+n) W y L) : ∃ z, Racha d W z L ∧ 2^n*y≡z [MOD 3^W] := by
  induction n generalizing y with
  | zero => exact ⟨y,g,by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨x,t,p⟩ := anterior a h (by omega : limiteComun W≤d+n) g
    obtain ⟨z,u,r⟩ := ih t
    exact ⟨z,u,by rw [pow_succ,mul_assoc];exact ((multiplica p).mul_left _).trans r⟩

theorem igual (g : Racha d W z L) (f : Racha t W y L) (h : z≡y [MOD 3^W]) : z=y := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt (cotas g).1,Nat.mod_eq_of_lt (cotas f).1] at h

theorem repite (g : Racha d (w+1) y L) : Racha (d+largo w) (w+1) y L := by
  obtain ⟨z,t,p⟩ := tira g (largo w)
  have e := ((periodo w).symm.mul_right z).trans p
  rw [one_mul] at e
  rwa [←igual t g e]

theorem vuelta (a : 1≤L) (h : Minimo L (w+1)) (l : limiteComun (w+1)≤d) :
    Racha (d+largo w) (w+1) y L ↔ Racha d (w+1) y L := by
  refine ⟨fun g=>?_,repite⟩
  obtain ⟨z,t,p⟩ := recoge a h l g
  have e := ((periodo w).symm.mul_right y).trans p
  rw [one_mul] at e
  rwa [igual g t e]

end CodexBAvocetasElPeriodoDeLasRachasMinimas
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.multiplica
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.tira
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.recoge
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.igual
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.repite
#print axioms CodexBAvocetasElPeriodoDeLasRachasMinimas.vuelta
