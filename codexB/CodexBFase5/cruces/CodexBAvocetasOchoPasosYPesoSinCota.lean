import CodexBAvocetasDesdeLaTerceraAltura

/- Codex B · R1094 · Avocetas. Hay pesos arbitrariamente grandes con plazo mínimo d+8, en contraste con el catálogo a plazo d. La fase siguiente de nueve también es exacta. -/
namespace CodexBAvocetasOchoPasosYPesoSinCota
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der toca)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasLosImparesDelBorde (fila mas)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasUnRepresentantePorResiduo (representante reuniones)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta vuelve reduce fase)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (tabla extremo muestra finito repite siguiente)
open CodexBAvocetasLasPrimerasFasesDelBorde (siete ocho nueve)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasDesdeLaTerceraAltura (masTiempo siete_desde ocho_desde nueve_desde)

def Primero (d t : ℕ) :=
  extremo d t=true ∧ ∀ q<d+t, acierta q (numero 0 1 d (2^d-1))≠true

theorem anterior (d t : ℕ) :
    Primero d (t+1) ↔ extremo d (t+1)=true ∧ extremo d t≠true := by
  constructor
  · exact fun u=>⟨u.1,u.2 (d+t) (by omega)⟩
  rintro ⟨u,v⟩
  exact ⟨u,fun q h g=>v (CodexBAvocetasTransportarLosCuatroRelojes.mas g (by omega))⟩

theorem primer_ocho (g : 3≤d) : Primero d 8 ↔ d%64=30 := by
  rw [anterior d 7]
  exact ⟨fun v=>(ocho_desde g).mp v.1,fun h=>⟨(ocho_desde g).mpr h,siete_desde g⟩⟩

theorem primer_nueve (g : 3≤d) : Primero d 9 ↔ d%128=78 := by
  rw [anterior d 8,ne_eq,nueve_desde g,ocho_desde g]
  omega

theorem maximo (d : ℕ) : peso d (2^d-1)=d := by
  apply unos
  rw [Nat.sub_add_cancel (show 0<2^d by positivity)]

theorem sin_cota (W : ℕ) : ∃ d i, 0 < i ∧ i<2^d ∧ peso d i>W ∧
    acierta (d+8) (numero 0 1 d i)=true ∧ ∀ q<d+8, acierta q (numero 0 1 d i)≠true := by
  let d := 30+64*W
  have h : 3≤d := by unfold d;omega
  have p := (primer_ocho h).mpr (by unfold d;omega)
  have v := Nat.pow_le_pow_right (by decide : 0<2) h
  exact ⟨d,2^d-1,by omega,by omega,by rw [maximo];unfold d;omega,p⟩

end CodexBAvocetasOchoPasosYPesoSinCota
#print axioms CodexBAvocetasOchoPasosYPesoSinCota.anterior
#print axioms CodexBAvocetasOchoPasosYPesoSinCota.primer_ocho
#print axioms CodexBAvocetasOchoPasosYPesoSinCota.primer_nueve
#print axioms CodexBAvocetasOchoPasosYPesoSinCota.maximo
#print axioms CodexBAvocetasOchoPasosYPesoSinCota.sin_cota
