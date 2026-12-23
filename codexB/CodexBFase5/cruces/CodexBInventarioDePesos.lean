import CodexBMinimoDePatrones

/- Codex B · El recuento local de los pesos de cada salida es
   el mismo en cada una de las cinco clases de origen módulo nueve.
   Las columnas distinguen el destino de la pieza de catorce. -/
namespace CodexBInventarioDePesos
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCuentaCatorce CodexBTextoDeUves
open QuinceMenos
open CodexBCincoCopias (Valida)
variable {i r k : ℕ}

def padres (i : ℕ) := pendientes.filter (fun r=>decide (r%9=i))
def extra (r : ℕ) := peso 16 r-11
def tipo (r : ℕ) := if emite r then salida r else 8

def cubetas (L : List ℕ) :=
    [L.count 0,L.count 1,L.count 2,L.count 3,L.count 4,L.count 5]
def recuento (i j : ℕ) := cubetas (((padres i).filter (fun r=>tipo r==j)).map extra)
def esperado (j : ℕ) : List ℕ :=
  if j=0 then [6,1,0,0,0,0] else if j=1 then [1,0,0,0,0,0]
  else if j=8 then [482,478,248,77,14,1] else [18,7,1,0,0,0]
def tipos : List ℕ := [0,1,3,7,8]

def verifica (i : ℕ) := tipos.all fun j=>recuento i j==esperado j

set_option maxHeartbeats 200000000
set_option maxRecDepth 65000
set_option Elab.async false

theorem cero : verifica 0=true := by decide +kernel
theorem uno : verifica 1=true := by decide +kernel
theorem tres : verifica 3=true := by decide +kernel
theorem seis : verifica 6=true := by decide +kernel
theorem siete : verifica 7=true := by decide +kernel

attribute [local irreducible] T iterar peso pendientes padres extra tipo
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem cuenta (p : Valida i) (q : k∈tipos) : recuento i k=esperado k := by
  have e : verifica i=true := by
    rcases p with rfl|rfl|rfl|rfl|rfl
    · exact cero
    · exact uno
    · exact tres
    · exact seis
    exact siete
  exact beq_iff_eq.mp (List.all_eq_true.mp e k q)

theorem clase : r∈padres i ↔ Padre r ∧ r%9=i := by
  rw [padres,List.mem_filter,decide_eq_true_eq];rfl

theorem distintos (i : ℕ) : (padres i).Nodup := by
  rw [padres]
  exact CodexBPadresAltos.sin_repeticiones.filter _

theorem tamano (r : ℕ) : extra r≤5 := by rw [extra];have := CodexBTrazo.cota 16 r;omega

theorem caso (r : ℕ) : tipo r∈tipos := by
  rw [tipo,salida]
  split_ifs <;> decide

end CodexBInventarioDePesos
#print axioms CodexBInventarioDePesos.cero
#print axioms CodexBInventarioDePesos.uno
#print axioms CodexBInventarioDePesos.tres
#print axioms CodexBInventarioDePesos.seis
#print axioms CodexBInventarioDePesos.siete
#print axioms CodexBInventarioDePesos.cuenta
#print axioms CodexBInventarioDePesos.tamano
