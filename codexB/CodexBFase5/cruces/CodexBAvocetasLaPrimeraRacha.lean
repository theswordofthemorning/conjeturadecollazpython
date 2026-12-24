import CodexBAvocetasUnaAlturaParaElPesoMinimo

/- Codex B · R1037 · Avocetas. El menor peso alcanzable existe para cada longitud. Desde el límite común, llegar a ese peso en un piso más sólo permite añadir un par. -/
namespace CodexBAvocetasLaPrimeraRacha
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

def Minimo (L W : ℕ) := Hay L W ∧ ∀ u, Hay L u → W≤u

theorem positiva (h : Racha d w y L) : 1≤w := by
  obtain ⟨t,p,f⟩ := h
  have a := f 0 (by omega)
  by_contra! b
  rw [show w=0 by omega] at a
  have := nulo a
  omega

theorem cotas (h : Racha d w y L) : y<3^w ∧ y%3≠0 := by
  obtain ⟨t,p,f⟩ := h
  have a := f 0 (by omega)
  exact ⟨limite a,unidad a (positiva ⟨t,p,f⟩)⟩

theorem existe (L : ℕ) : ∃ W, Minimo L W := by
  classical
  obtain ⟨W,v,H,s,_⟩ := CodexBAvocetasUnaAlturaDeSemillas.existen L
  have g := s 1 (by decide) (one_lt_pow₀ (by decide : 1<3) (by omega))
  have f : ∃ u, Hay L u := ⟨W,H,W,1,le_rfl,g⟩
  exact ⟨Nat.find f,Nat.find_spec f,fun _ h=>Nat.find_min' f h⟩

theorem minimo (a : 1≤L) : Minimo L W ↔
    bajos L W=true ∧ ∀ u<W, bajos L u=false := by
  simp only [Minimo,←decide_peso a,Bool.eq_false_iff]
  constructor
  · exact fun ⟨h,f⟩=>⟨h,fun u l p=>(f u p).not_gt l⟩
  exact fun ⟨h,f⟩=>⟨h,fun u l=>le_of_not_gt (fun p=>f u p l)⟩

theorem hay (a : 1≤L) (h : Minimo L W) :
    ∃ y, Racha (limiteComun W) W y L := by
  obtain ⟨u,z,t,k⟩ := (una a).mp h.1
  have v := h.2 u ⟨_,_,_,le_rfl,k⟩
  rw [show u=W by omega] at k
  exact ⟨z,k⟩

theorem anterior (a : 1≤L) (h : Minimo L W) (l : limiteComun W≤d)
    (g : Racha (d+1) W y L) : ∃ z, Racha d W z L ∧ Paso W z 0 y := by
  obtain ⟨u,z,b,t,p,e,_⟩ := recorta g l a le_rfl
  have v := h.2 u ⟨_,_,_,le_rfl,t⟩
  rw [show u=W by omega] at t p
  rw [show b=0 by omega] at p
  exact ⟨z,t,p⟩

end CodexBAvocetasLaPrimeraRacha
#print axioms CodexBAvocetasLaPrimeraRacha.positiva
#print axioms CodexBAvocetasLaPrimeraRacha.cotas
#print axioms CodexBAvocetasLaPrimeraRacha.existe
#print axioms CodexBAvocetasLaPrimeraRacha.minimo
#print axioms CodexBAvocetasLaPrimeraRacha.hay
#print axioms CodexBAvocetasLaPrimeraRacha.anterior
