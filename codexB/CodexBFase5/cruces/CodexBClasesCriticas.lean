import CodexBInversionTernaria

/- Codex B · Noventa y cinco clases ternarias sin entradas en la
   banda 16 a 43. Cada fila es (resto, cantidad de tritos). -/
namespace CodexBClasesCriticas
open CodexBInversionTernaria (ausente)
set_option maxRecDepth 30000
set_option maxHeartbeats 400000000
set_option Elab.async false

def ningun (a : ℕ × ℕ) := ausente 27 a.2 a.1
def l0 : List (ℕ × ℕ) :=
  [(513801205,22),(604228462,24),(1600612837,23),(2117173489,22),(2231732122,21)]
def l1 : List (ℕ × ℕ) :=
  [(4922006416,22),(5718516523,22),(6382044916,22),(7544306383,21),(8172179620,21)]
def l2 : List (ℕ × ℕ) :=
  [(10143397969,21),(12577526692,23),(14460938809,22),(14551366066,22),(16842398119,23)]
def l3 : List (ℕ × ℕ) :=
  [(18229199056,24),(18635647264,23),(20958832312,22),(23037879895,22),(26259057853,23)]
def l4 : List (ℕ × ℕ) :=
  [(26639222929,23),(30126007330,23),(33509470930,26),(37114157662,23),(47559929335,23)]
def l5 : List (ℕ × ℕ) :=
  [(48078266542,23),(49594930936,23),(58020282538,23),(63366347680,23),(67849516456,23)]
def l6 : List (ℕ × ℕ) :=
  [(69138161557,24),(71967420142,24),(78940988944,23),(87683411230,23),(87773838487,23)]
def l7 : List (ℕ × ℕ) :=
  [(87964887076,23),(89415923677,23),(89919679354,23),(90854074600,23),(91737764350,23)]
def l8 : List (ℕ × ℕ) :=
  [(92507961472,23),(103833799396,24),(110322048553,24),(119345946685,24),(120151282471,24)]
def l9 : List (ℕ × ℕ) :=
  [(121300738963,24),(127652649757,25),(143753437492,24),(144809727487,24),(162638396098,24)]
def l10 : List (ℕ × ℕ) :=
  [(187516625020,24),(194662399993,24),(197491658578,24),(213003059668,27),(221268030100,24)]
def l11 : List (ℕ × ℕ) :=
  [(232244943955,24),(245675520907,24),(245926475116,24),(270333965923,24),(281659803847,25)]
def l12 : List (ℕ × ℕ) :=
  [(378701126629,25),(390829064119,26),(465974057455,25),(622248236215,25),(646906681231,25)]
def l13 : List (ℕ × ℕ) :=
  [(730969671931,25),(767401779427,25),(769324300342,25),(802755689281,25),(825598170403,25)]
def l14 : List (ℕ × ℕ) :=
  [(842546772763,25),(1202170885711,26),(1342721205592,26),(1445657153335,26),(1520547210043,26)]
def l15 : List (ℕ × ℕ) :=
  [(1597425293149,27),(1812016557934,27),(1972264918687,26),(2095866636208,26),(2355707881996,26)]
def l16 : List (ℕ × ℕ) :=
  [(2943155245651,27),(3422663908702,27),(3602157497440,27),(6048459605149,27),(6144023325769,28)]
def l17 : List (ℕ × ℕ) :=
  [(6510219005500,29),(6963586486288,27),(7451567476144,27),(11200029533503,28),(11593950662158,28)]
def l18 : List (ℕ × ℕ) :=
  [(19390486091452,28),(19605077356237,28),(21367492846819,28),(21761413975474,28),(51869882786767,29)]
def clases := l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++ l16 ++ l17 ++ l18
def pertenece (z : ℕ) := ∃ a∈clases, z%3^a.2=a.1

private theorem n0 : l0.all ningun=true := by decide +kernel
private theorem n1 : l1.all ningun=true := by decide +kernel
private theorem n2 : l2.all ningun=true := by decide +kernel
private theorem n3 : l3.all ningun=true := by decide +kernel
private theorem n4 : l4.all ningun=true := by decide +kernel
private theorem n5 : l5.all ningun=true := by decide +kernel
private theorem n6 : l6.all ningun=true := by decide +kernel
private theorem n7 : l7.all ningun=true := by decide +kernel
private theorem n8 : l8.all ningun=true := by decide +kernel
private theorem n9 : l9.all ningun=true := by decide +kernel
private theorem n10 : l10.all ningun=true := by decide +kernel
private theorem n11 : l11.all ningun=true := by decide +kernel
private theorem n12 : l12.all ningun=true := by decide +kernel
private theorem n13 : l13.all ningun=true := by decide +kernel
private theorem n14 : l14.all ningun=true := by decide +kernel
private theorem n15 : l15.all ningun=true := by decide +kernel
private theorem n16 : l16.all ningun=true := by decide +kernel
private theorem n17 : l17.all ningun=true := by decide +kernel
private theorem n18 : l18.all ningun=true := by decide +kernel

theorem excluidas : clases.all ningun=true := by
  simp only [clases,List.all_append,Bool.true_and,n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18]

theorem cantidad : clases.length=95 := by decide +kernel
theorem tritos : clases.all (fun a=>decide (21≤a.2 ∧ a.2≤29 ∧ a.1<3^a.2) && a.1%9==7)=true :=
  by decide +kernel

end CodexBClasesCriticas
#print axioms CodexBClasesCriticas.excluidas
#print axioms CodexBClasesCriticas.cantidad
#print axioms CodexBClasesCriticas.tritos
