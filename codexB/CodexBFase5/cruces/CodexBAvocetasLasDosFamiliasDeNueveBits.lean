import CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir

/- Codex B · R889 · Avocetas. Enunciado de incidencia comprobado fuera de Lean. Una orden utiliza exactamente la quinta altura. El transporte de los pesos sólo lee nueve bits. -/
namespace CodexBAvocetasLasDosFamiliasDeNueveBits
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

def Legal (d z : ℕ) (t : Orden) :=
  t.1≤9 ∧ t.2.1≤5 ∧ 5≤t.1+t.2.1 ∧ salto t≤4200 ∧ t.2.2<salto t ∧
  t.2.1+peso t.1 (d*t.2.2+z)=5

def Pide (d z i s : ℕ) :=
  (s=8 ∧ i<24 ∧ (d*i+z)%8=0) ∨ (s=4 ∧ i<320 ∧ (d*i+z)%4=3)

def Incidencia : Prop :=
  ∀ d<512, d%8=1 ∨ d%8=3 → ∀ z<512, ∀ i s, Pide d z i s →
    ∃ l : List Orden, (∀ t∈l, Legal d z t) ∧ Pareja (claves l) i (s+i)

theorem peso_copia (e : k≤9) (D i y : ℕ) :
    peso k (D*i+y)=peso k (D%512*i+y%512) := by
  have h : D*i+y ≡ D%512*i+y%512 [MOD 512] :=
    ((Nat.mod_modEq D 512).symm.mul_right _).add (Nat.mod_modEq y 512).symm
  have a : 2^k∣512 := pow_dvd_pow 2 e
  rw [resto k,resto k (D%512*i+y%512),show (D*i+y)%2^k=(D%512*i+y%512)%2^k from h.of_dvd a]

theorem copia (u : Legal (D%512) (y%512) t) : Legal D y t := by
  obtain ⟨a,b,c,e,l,h⟩ := u
  refine ⟨a,b,c,e,l,?_⟩
  rw [peso_copia a]
  exact h

theorem traduce (h : Incidencia) (a : Pide (3^w) y i s) :
    ∃ l : List Orden, (∀ t∈l, Legal (3^w) y t) ∧ Pareja (claves l) i (s+i) := by
  have r := potencia w
  have b : 3^w*i+y ≡ 3^w%512*i+y%512 [MOD 512] :=
    ((Nat.mod_modEq _ 512).symm.mul_right _).add (Nat.mod_modEq y 512).symm
  have b8 : (3^w*i+y)%8=(3^w%512*i+y%512)%8 := b.of_dvd (by decide)
  have b4 : (3^w*i+y)%4=(3^w%512*i+y%512)%4 := b.of_dvd (by decide)
  have p : Pide (3^w%512) (y%512) i s := by
    unfold Pide at a ⊢
    rwa [←b8,←b4]
  obtain ⟨l,q,e⟩ := h (3^w%512) (by omega) (by omega) (y%512) (by omega) i s p
  exact ⟨l,fun t n=>copia (q t n),e⟩

end CodexBAvocetasLasDosFamiliasDeNueveBits
#print axioms CodexBAvocetasLasDosFamiliasDeNueveBits.peso_copia
#print axioms CodexBAvocetasLasDosFamiliasDeNueveBits.copia
#print axioms CodexBAvocetasLasDosFamiliasDeNueveBits.traduce
