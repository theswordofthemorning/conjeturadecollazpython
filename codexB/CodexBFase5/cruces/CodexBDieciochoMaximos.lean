import CodexBMaximoEnBase

/- Codex B · Generado por control/CodexBMaximos.py --lean.
   Los orígenes de cada representante se vuelven a verificar en Lean. -/
namespace CodexBDieciochoMaximos
open CodexBMaximoEnBase
open CodexBTarjetas45 (finales)
set_option maxRecDepth 50000
set_option maxHeartbeats 400000000
set_option Elab.async false

def c0 : Base := ⟨558043,16,2052531857647,
  [2815543791,8446631983,25339898527,76019690143,228059062687,228059070447,228059088111,2052531526311,2052531857647]⟩
def c1 : Base := ⟨4523560,16,16638056571519,
  [22823122335,68469367231,68469367911,205408105599,16638056571519]⟩
def c2 : Base := ⟨5108344,16,18788944037607,
  [8591195295,25773585519,25773585855,695886815559,2087660468719,6262981389055,18788944037607]⟩
def c3 : Base := ⟨14680222,16,53995164159007,
  [222202320543,666606962523,666606964159,1999820887323,1999820887975,53995163985915,53995164159007]⟩
def c4 : Base := ⟨27418534,16,100847810406567,
  [1245034693735,3735104089327,11205312267391,33615936823131,100847810406567]⟩
def c5 : Base := ⟨40287274,16,148180182524763,
  [203264996379,609794989551,1829384960763,1829384967495,5488154893423,5488154905071,16464464714395,148180182524763]⟩
def c6 : Base := ⟨20436073,17,25055232306735,
  [927971561151,927971566063,927971566875,2783914680987,8351744095263,25055232306735]⟩
def c7 : Base := ⟨48248620,17,59154240767335,
  [27048121023,6572693408799,19718080255303,59154240767335]⟩
def c8 : Base := ⟨50930881,17,62442772397415,
  [20814257459503,62442772397415]⟩
def c9 : Base := ⟨54176929,17,66422523550143,
  [273343718215,7380280397467,7380280403359,66422523550143]⟩
def c10 : Base := ⟨38125906,18,15581164276315,
  [7124446375,64120017391,1731240472219,5193721409983,15581164276315]⟩
def c11 : Base := ⟨177314515,18,72464286790683,
  [99402313839,298206941343,894620824047,894620824063,8051587414719,8051587416303,24154762262439,72464286790683]⟩
def c12 : Base := ⟨191308876,18,78183454171551,
  [965227829275,8687050462767,26061151384603,78183454171551]⟩
def c13 : Base := ⟨39463792,19,5375975638143,
  [66370069531,199110208539,199110208543,1791991878271,1791991881063,5375975638107,5375975638143]⟩
def c14 : Base := ⟨197680174,19,26929084772655,
  [997373510299,2992120529407,8976361593535,26929084772655]⟩
def c15 : Base := ⟨604228462,20,27437112433767,
  [9145704144543,27437112433767]⟩
def c16 : Base := ⟨2231732122,20,101339624013039,
  [33779874670695,101339624013039]⟩
def c17 : Base := ⟨8172179620,21,123695492231239,
  [123695492231239]⟩

def bases := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17]

theorem estan : enlaza bases=true := by decide +kernel

private theorem b0 : valida c0=true := by decide +kernel
private theorem b1 : valida c1=true := by decide +kernel
private theorem b2 : valida c2=true := by decide +kernel
private theorem b3 : valida c3=true := by decide +kernel
private theorem b4 : valida c4=true := by decide +kernel
private theorem b5 : valida c5=true := by decide +kernel
private theorem b6 : valida c6=true := by decide +kernel
private theorem b7 : valida c7=true := by decide +kernel
private theorem b8 : valida c8=true := by decide +kernel
private theorem b9 : valida c9=true := by decide +kernel
private theorem b10 : valida c10=true := by decide +kernel
private theorem b11 : valida c11=true := by decide +kernel
private theorem b12 : valida c12=true := by decide +kernel
private theorem b13 : valida c13=true := by decide +kernel
private theorem b14 : valida c14=true := by decide +kernel
private theorem b15 : valida c15=true := by decide +kernel
private theorem b16 : valida c16=true := by decide +kernel
private theorem b17 : valida c17=true := by decide +kernel

theorem todas : bases.all valida=true := by
  simp only [bases,List.all_cons,List.all_nil,Bool.true_and,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17]

end CodexBDieciochoMaximos
#print axioms CodexBDieciochoMaximos.estan
#print axioms CodexBDieciochoMaximos.todas
