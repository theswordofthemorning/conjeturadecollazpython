import CodexBRecuperaLaEntrada

/- Codex B · Siete entradas de 28 fijan el origen de la lectura
   a nueve tritos. Tres entradas de 14 distinguen las clases de
   destino, con la única simetría de 3 y 7. -/
namespace CodexBClavesDeEntrada
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCuentaCatorce QuinceMenos
open CodexBSelloDeEntrada CodexBCorteCatorce
open CodexBCincoCopias (bits marca Valida)
variable {r s u d e t i k : ℕ}

def clave (x : ℕ) := x/27%19683

def posibles : List ℕ :=
  [28,60,546,789,1275,1518,2004,2247,2263,2279,2287,2295,2319,2323,
  2327,2351,2355,2383,2387,2409,2419,2441,2467,2473,2490,2521,2522,2554,
  2593,2602,2674,2733,2976,3462,3705,4434,4450,4466,4474,4482,4506,4510,
  4514,4538,4542,4570,4574,4596,4606,4628,4654,4660,4677,4708,4709,4741,
  4780,4789,4861,4920,5163,5649,6621,6653,6685,6733,6805,6913,7075,7107,
  7318,7350,7836,8079,8808,8824,8840,8848,8856,8880,8884,8888,8912,8916,
  8944,8948,8970,8980,9002,9028,9034,9051,9082,9083,9115,9154,9163,9235,
  9294,9537,10023,10266,10752,10995,11011,11027,11035,11043,11067,11071,11075,11099,
  11103,11131,11135,11157,11167,11189,11215,11221,11238,11269,11270,11302,11341,11350,
  11422,11481,11724,12210,13182,13214,13246,13294,13366,13474,13636,13668,13879,13911,
  14640,15369,15385,15401,15409,15417,15441,15445,15449,15473,15477,15505,15509,15531,
  15541,15563,15589,15595,15612,15643,15644,15676,15715,15724,15796,15855,16098,16584,
  17313,17556,18042,18285,18771]

def senal (i k : ℕ) := (k=4482 → i=0) ∧ (k=8808 → i=1 ∨ i=3 ∨ i=7) ∧
    (k=11269 → i=3 ∨ i=7)
instance (i k : ℕ) : Decidable (senal i k) := by unfold senal;infer_instance

def admite (i k : ℕ) := (bits posibles).testBit k && decide (senal i k)
def largoBien (k : ℕ) := (bits posibles).testBit k &&
    decide (k≠4482 ∧ k≠8808 ∧ k≠11269)
def claseBien (t i : ℕ) := !decide (Envia t i) || admite i (clave (corto t i))
def clases : List ℕ := [0,1,3,6,7]
def anclas : List ℕ := [17556,18771,2004,2247,13911,7107,10752]
def encajan (d : ℕ) := anclas.all (fun x=>(bits posibles).testBit ((x+d)%19683))
def dif (z : ℕ) := (z+19683-17556)%19683
def desde (r : ℕ) := (clave (largo r))

set_option maxHeartbeats 300000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem largas : pendientes.all (fun t=>largoBien (desde t))=true := by decide +kernel
theorem cortas : fuente.all (fun t=>clases.all (claseBien t))=true := by decide +kernel
theorem filtro : posibles.all (fun z=> !encajan (dif z) || decide (dif z=0))=true :=
  by decide +kernel
theorem genera : [27,667,511,91,495,159,1663].all (fun t=>pendientes.contains t)=true ∧
    [27,667,511,91,495,159,1663].map desde=anclas := by decide +kernel
theorem muestras :
    (Padre 469951 ∧ Envia 469951 0 ∧ clave (corto 469951 0)=4482) ∧
    (Padre 441087 ∧ Envia 441087 1 ∧ clave (corto 441087 1)=8808) ∧
    (Padre 223399 ∧ Envia 223399 3 ∧ clave (corto 223399 3)=11269) ∧
    (Padre 343207 ∧ Envia 343207 7 ∧ clave (corto 343207 7)=11269) :=
  by unfold Padre;decide +kernel

set_option maxHeartbeats 750000
set_option maxRecDepth 5000
attribute [local irreducible] T iterar peso pendientes fuente posibles
theorem incluido (p : Padre t) (i : ℕ) : desde t∈posibles ∧ senal i (desde t) := by
  have a := List.all_eq_true.mp largas _ p
  rw [largoBien,Bool.and_eq_true,decide_eq_true_eq,CodexBCincoCopias.marca] at a
  exact ⟨a.1,by unfold senal;omega⟩

theorem presente (p : t∈fuente) (q : Envia t i) (v : Valida i) :
    clave (corto t i)∈posibles ∧ senal i (clave (corto t i)) := by
  have h : i∈clases := by simpa [clases,Valida] using v
  have a := List.all_eq_true.mp (List.all_eq_true.mp cortas _ p) _ h
  simpa only [claseBien,q,decide_true,Bool.not_true,Bool.false_or,admite,
    Bool.and_eq_true,decide_eq_true_eq,CodexBCincoCopias.marca] using a

theorem rigido (h : ∀ x∈anclas, (x+d)%19683∈posibles) (g : d<19683) : d=0 := by
  have a := List.all_eq_true.mp filtro _ (h 17556 (by simp [anclas]))
  rw [show dif ((17556+d)%19683)=d by rw [dif];omega] at a
  have f : encajan d=true := List.all_eq_true.mpr fun x u=>(CodexBCincoCopias.marca _).mpr (h x u)
  simpa only [f,Bool.not_true,Bool.false_or,decide_eq_true_eq] using a

end CodexBClavesDeEntrada
#print axioms CodexBClavesDeEntrada.largas
#print axioms CodexBClavesDeEntrada.cortas
#print axioms CodexBClavesDeEntrada.filtro
#print axioms CodexBClavesDeEntrada.genera
#print axioms CodexBClavesDeEntrada.muestras
#print axioms CodexBClavesDeEntrada.rigido
