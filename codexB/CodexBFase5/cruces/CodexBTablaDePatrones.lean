import CodexBDoscientosCincuenta

/- Codex B · Representantes explícitos para leer el veredicto de
   los 6800 padres. Los trece opuestos y los cuatro cortos se
   representan a sí mismos. Para el resto se dan 22 representantes. -/
namespace CodexBTablaDePatrones
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBPatronPropio
open CodexBSeisSalidas CodexBCuentaCatorce QuinceMenos
open CodexBCambiaTresSiete (Parecidas)
variable {r s : ℕ}

def modelos : List ℕ := [27,667,111,447,
  33279,229887,426495,492031,
  70683,93951,97383,159487,162919,267291,293991,332827,356095,463899,487167,490599,529435,
  18927,11935,8319,2715,
  1791,4699,511,1383,3375,16111,5223,159,24903,91,11199,11931,308863,112255]

def clase (r a b c d : ℕ) := if r%9=0 then a else if r%9=1 then b else if r%9=6 then d else c

def entrada (r : ℕ) := 4*iterar 16 r%243∈CodexBDoscientosCincuenta.lista
instance (r : ℕ) : Decidable (entrada r) := by unfold entrada;infer_instance

def modelo (r : ℕ) :=
  if opuesto r ∨ corto r then r
  else if peso 16 r=11 then
    if especial r then (if r%9=1 then 308863 else 112255)
    else if emite r then clase r 24903 91 11199 11931
    else if entrada r then clase r 3375 16111 5223 159
    else clase r 1791 4699 511 1383
  else if intermedio r then clase r 18927 11935 8319 2715
  else clase r 27 667 111 447

def Vale (r s : ℕ) :=
  r=s ∨ (Parecidas (r%9) (s%9) ∧
    ((unidades r=0 ∧ unidades s=0) ∨
      (Activo r ∧ Activo s ∧ peso 16 r=peso 16 s ∧ (emite r ↔ emite s) ∧
        (especial r ↔ especial s) ∧
        ((peso 16 r=11 ∧ (entrada r ↔ entrada s)) ∨ (intermedio r ∧ intermedio s)))))

instance (r s : ℕ) : Decidable (Vale r s) := by unfold Vale Parecidas Activo;infer_instance

def bien (r : ℕ) := modelos.contains (modelo r) && decide (Vale r (modelo r))

set_option maxRecDepth 64000
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem cuenta : modelos.length=39 ∧ modelos.Nodup := by decide +kernel
theorem son_padres : modelos.all (fun r=>pendientes.contains r)=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes modelos
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

theorem padre (p : r∈modelos) : Padre r :=
  List.contains_iff_mem.mp (List.all_eq_true.mp son_padres _ p)

theorem suficiente (p : Padre r) (q : Padre s) (v : Vale r s) : r=s ∨ Coinciden r s := by
  rcases v with e|⟨e,i⟩
  · exact .inl e
  refine .inr ⟨e,?_⟩
  rcases i with j|⟨a,b,l,m,n,t⟩
  · exact .inl j
  refine .inr ⟨a,b,l,⟨by rw [l],m,?_⟩,n⟩
  rcases t with ⟨h,g⟩|⟨f,g⟩
  · rw [CodexBDoscientosCincuenta.criterio p h,CodexBDoscientosCincuenta.criterio q (l ▸ h)]
    exact g
  exact ⟨fun _=>CodexBDoscientosCincuenta.doce q g,fun _=>CodexBDoscientosCincuenta.doce p f⟩

end CodexBTablaDePatrones
#print axioms CodexBTablaDePatrones.cuenta
#print axioms CodexBTablaDePatrones.son_padres
#print axioms CodexBTablaDePatrones.suficiente
