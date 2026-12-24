import CodexBAvocetasLaPruebaFinitaDeUnMargen

/- Codex B · R1027 · Avocetas. Tres comprobaciones binarias para las rachas, las semillas y el margen. La última decide un enunciado sobre infinitas alturas. -/
namespace CodexBAvocetasElAlgoritmoDelMargen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes propaga minimo techo)

def racha (d w y L : ℕ) :=
  (List.range (2^d)).any fun t=>decide (0<t) &&
    (List.range (L+1)).all fun j=>decide (t+j<2^d ∧ peso d (t+j)=w ∧ iterar d (t+j)=y)

def semillas (L W H : ℕ) :=
  (List.range (3^W)).all fun y=>decide (y%3=0) || racha H W y L

def margen (L W H C : ℕ) :=
  (List.range (H-C)).all fun d=>
    (List.range (2^d)).all fun i=>decide (peso d i≠W) || racha (d+C) W (iterar d i) L

theorem lectura (d w y L : ℕ) : racha d w y L=true ↔ Racha d w y L := by
  simp only [racha,List.any_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Bool.and_eq_true,Nat.lt_succ_iff]
  constructor
  · rintro ⟨t,_,p,g⟩
    exact ⟨t,p,fun j l=>⟨(g j l).1,(g j l).2.1,(g j l).2.2⟩⟩
  rintro ⟨t,p,g⟩
  have a := (g 0 (by omega)).bajo
  exact ⟨t,by omega,p,fun j l=>⟨(g j l).bajo,(g j l).cuenta,(g j l).valor⟩⟩

theorem lee (L W H : ℕ) : semillas L W H=true ↔ Semillas L W H := by
  simp only [semillas,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,lectura]
  exact ⟨fun g y p t=>(g y t).resolve_left p,fun h y t=>or_iff_not_imp_left.mpr (fun p=>h y p t)⟩

theorem acota (L W H C : ℕ) : margen L W H C=true ↔ Pendientes L W H C := by
  simp only [margen,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,lectura]
  constructor
  · intro g d e i y f
    rw [←f.valor]
    exact (g d (by omega) i f.bajo).resolve_left (not_not.mpr f.cuenta)
  intro g d e i t
  by_cases h : peso d i=W
  · exact .inr (g d (by omega) i _ ⟨t,h,rfl⟩)
  exact .inl h

theorem decide_margen (v : 1≤W) (s : semillas L W H=true) :
    margen L W H C=true ↔ Copia L W C :=
  (acota ..).trans (minimo v ((lee ..).mp s)).symm

end CodexBAvocetasElAlgoritmoDelMargen
#print axioms CodexBAvocetasElAlgoritmoDelMargen.lectura
#print axioms CodexBAvocetasElAlgoritmoDelMargen.lee
#print axioms CodexBAvocetasElAlgoritmoDelMargen.acota
#print axioms CodexBAvocetasElAlgoritmoDelMargen.decide_margen
