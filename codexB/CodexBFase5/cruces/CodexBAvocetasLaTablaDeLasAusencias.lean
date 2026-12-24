import CodexBAvocetasElPeriodoDeLasRachasMinimas

/- Codex B · R1039 · Avocetas. En el menor peso una sola tabla decide cada llegada y cada ausencia posterior por multiplicación modular. El período válido para todo el vector es explícito. -/
namespace CodexBAvocetasLaTablaDeLasAusencias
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

theorem coloca (g : Racha d W z L) (v : y<3^W) (h : 2^n*y≡z [MOD 3^W]) :
    Racha (d+n) W y L := by
  obtain ⟨x,t,r⟩ := tira g n
  have a : x≡y [MOD 3^W] := (r.trans h.symm).cancel_left_of_coprime (dos_potencias _ _)
  rwa [←a.eq_of_lt_of_lt (cotas t).1 v]

theorem tabla (p : 1≤L) (h : Minimo L W) (l : limiteComun W≤d) (v : y<3^W) :
    Racha (d+n) W y L ↔ Racha d W (2^n*y%3^W) L := by
  refine ⟨fun a=>?_,fun t=>coloca t v (Nat.mod_modEq _ _).symm⟩
  obtain ⟨z,t,e⟩ := recoge p h l a
  unfold Nat.ModEq at e
  rwa [e,Nat.mod_eq_of_lt (cotas t).1]

theorem calcula (p : 1≤L) (h : Minimo L W) (l : limiteComun W≤d) (v : y<3^W) :
    Racha d W y L ↔ racha (limiteComun W) W (2^(d-limiteComun W)*y%3^W) L=true := by
  rw [lectura,←tabla p h le_rfl v,Nat.add_sub_of_le l]

theorem faltan (p : 1≤L) (h : Minimo L (w+1)) (l : limiteComun (w+1)≤d) :
    racha (d+2*3^w) (w+1) y L=false ↔ racha d (w+1) y L=false := by
  rw [Bool.eq_false_iff,Bool.eq_false_iff]
  apply not_congr
  rw [lectura,lectura]
  exact vuelta p h l

end CodexBAvocetasLaTablaDeLasAusencias
#print axioms CodexBAvocetasLaTablaDeLasAusencias.coloca
#print axioms CodexBAvocetasLaTablaDeLasAusencias.tabla
#print axioms CodexBAvocetasLaTablaDeLasAusencias.calcula
#print axioms CodexBAvocetasLaTablaDeLasAusencias.faltan
