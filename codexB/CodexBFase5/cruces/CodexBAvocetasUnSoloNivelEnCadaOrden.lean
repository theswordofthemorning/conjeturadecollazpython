import CodexBAvocetasLasDosFamiliasDeNueveBits

/- Codex B · R890 · Avocetas. Una orden legal transporta sus cuatro posiciones al mismo nivel w+5. Se conserva la columna exacta para contar después los fallos. -/
namespace CodexBAvocetasUnSoloNivelEnCadaOrden
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasCuatroListasParaTresNiveles (Orden salto fila claves)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro posiciones cambio lleva)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor par)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {D d z y i s k v w x r : ℕ} {f g : Fila} {t : Orden} {l : List Orden}

open CodexBAvocetasLasDosFamiliasDeNueveBits (Legal Pide Incidencia traduce)

def centro (D y : ℕ) (t : Orden) := iterar t.1 (D*t.2.2+y)

def Bien (w y : ℕ) (f : Fila) :=
  ∀ t, Legal (3^w) y t → cuatro f (3^(w+5)) (centro (3^w) y t)=false

theorem dato (u : Respeta f) (b : 0<w) (p : y%3≠0) (c : y<3^w)
    (a : Legal (3^w) y t) :
    (centro (3^w) y t)%3≠0 ∧ centro (3^w) y t<3^(w+5) ∧
    lee (posiciones f (3^w) y) (fila t.2.2 (salto t))=
      cuatro f (3^(w+5)) (centro (3^w) y t) := by
  obtain ⟨k,v,i⟩ := t
  obtain ⟨_,_,_,_,l,r⟩ := a
  change i<2^k*3^v at l
  change v+peso k (3^w*i+y)=5 at r
  have a : (3^w*i+y)%3≠0 := by
    have : 3∣3^w*i := dvd_mul_of_dvd_left (dvd_pow_self _ b.ne') _
    omega
  have t : 3^w*i+y<2^k*3^(v+w) := by
    apply lt_of_lt_of_le (show 3^w*i+y<3^w*(i+1) by rw [Nat.mul_succ];omega)
    exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)
  have j := interior (x:=3^w*i+y) (y:=2^k*3^(v+w)-(3^w*i+y)) (b:=3^(v+w)) (d:=k)
    (Nat.add_sub_of_le t.le) (by omega)
  have e : peso k (3^w*i+y)+(v+w)=w+5 := by omega
  rw [←pow_add,e] at j
  refine ⟨sigue a k,j,?_⟩
  rw [cambio,salto]
  dsimp only [centro]
  rw [mul_assoc,←pow_add,lleva u (show Trazo k (peso k (3^w*i+y)) (3^w*i+y)
    (iterar k (3^w*i+y)) from ⟨rfl,rfl⟩),←pow_add,e]

theorem localiza (u : Respeta f) (h : Fase (3^(w+5)) f) (b : 0<w) (p : y%3≠0)
    (c : y<3^w) : Bien w y f := by
  intro t a
  obtain ⟨o,r,_⟩ := dato u b p c a
  exact h _ o r

theorem varias (u : Respeta f) (h : Bien w y f) (b : 0<w) (p : y%3≠0) (c : y<3^w)
    (s : ∀ t∈l, Legal (3^w) y t) : lee (posiciones f (3^w) y) (claves l)=false := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have a := s t (by simp)
    rw [claves,List.flatMap_cons,junta,(dato u b p c a).2.2,h _ a,Bool.false_xor]
    exact ih (fun q a=>s _ (by simp [a]))

theorem igual (C : Incidencia) (u : Respeta f) (h : Bien w y f) (b : 0<w)
    (p : y%3≠0) (c : y<3^w) (a : Pide (3^w) y i s) :
    f (3^w*i+y)=f (s*3^w+(3^w*i+y)) := by
  obtain ⟨l,r,q⟩ := traduce C a
  have e := extremos q (varias u h b p c r)
  unfold posiciones at e
  rwa [show s*3^w+(3^w*i+y)=3^w*(s+i)+y by ring]

end CodexBAvocetasUnSoloNivelEnCadaOrden
#print axioms CodexBAvocetasUnSoloNivelEnCadaOrden.dato
#print axioms CodexBAvocetasUnSoloNivelEnCadaOrden.localiza
#print axioms CodexBAvocetasUnSoloNivelEnCadaOrden.varias
#print axioms CodexBAvocetasUnSoloNivelEnCadaOrden.igual
