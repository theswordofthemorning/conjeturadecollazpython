import CodexBAvocetasYaNoNacenRachas

/- Codex B · R1036 · Avocetas. Para saber si existe alguna racha de peso a lo sumo W en alguna altura basta una sola altura predeterminada, sin necesidad de comparar llegadas. -/
namespace CodexBAvocetasUnaAlturaParaElPesoMinimo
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

def Hay (L W : ℕ) := ∃ d w y, w≤W ∧ Racha d w y L

def bajos (L W : ℕ) :=
  let d := limiteComun W
  (List.range (2^d)).any fun i =>
    decide (0 < i ∧ i+L<2^d) && (List.range (L+1)).all fun j=>decide (peso d (i+j)≤W)

theorem avanza (h : Racha d w y L) (l : d≤H) : ∃ z, Racha H w z L := by
  induction H, l using Nat.le_induction with
  | base => exact ⟨y,h⟩
  | succ n _ ih =>
    obtain ⟨x,t⟩ := ih
    obtain ⟨z,q⟩ := elige w x (by decide : 0≤1)
    exact ⟨z,anade t q⟩

theorem reduce (a : 1≤L) (v : limiteComun W≤d) (h : Racha d w y L) (b : w≤W) :
    ∃ u z, u≤w ∧ Racha (limiteComun W) u z L := by
  induction d, v using Nat.le_induction generalizing w y with
  | base => exact ⟨w,y,le_rfl,h⟩
  | succ n l ih =>
    obtain ⟨u,z,j,g,_,e,_⟩ := recorta h l a b
    obtain ⟨r,t,p,f⟩ := ih g (by omega)
    exact ⟨r,t,by omega,f⟩

theorem una (a : 1≤L) : Hay L W ↔ ∃ u z, u≤W ∧ Racha (limiteComun W) u z L := by
  constructor
  · rintro ⟨d,w,y,p,h⟩
    rcases le_total d (limiteComun W) with l|l
    · obtain ⟨z,q⟩ := avanza h l
      exact ⟨w,z,p,q⟩
    obtain ⟨u,z,t,g⟩ := reduce a l h p
    exact ⟨u,z,by omega,g⟩
  rintro ⟨u,z,p,h⟩
  exact ⟨_,u,z,p,h⟩

theorem decide_peso (a : 1≤L) : bajos L W=true ↔ Hay L W := by
  rw [una a]
  simp only [bajos,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,_,⟨p,h⟩,f⟩
    exact ⟨_,_,by simpa using (f 0 (Nat.zero_le _)),CodexBAvocetasElLimiteDeLaPrimeraCopia.firma le_rfl f p h⟩
  rintro ⟨w,y,t,i,p,f⟩
  have b := (f L le_rfl).bajo
  exact ⟨i,by omega,⟨p,b⟩,fun j l=>by rw [(f j l).cuenta];exact t⟩

end CodexBAvocetasUnaAlturaParaElPesoMinimo
#print axioms CodexBAvocetasUnaAlturaParaElPesoMinimo.avanza
#print axioms CodexBAvocetasUnaAlturaParaElPesoMinimo.reduce
#print axioms CodexBAvocetasUnaAlturaParaElPesoMinimo.una
#print axioms CodexBAvocetasUnaAlturaParaElPesoMinimo.decide_peso
