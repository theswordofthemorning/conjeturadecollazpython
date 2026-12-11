import VicunasRampaLarga

namespace VicunasSegundoImpar
open VicunasRampaLarga

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem cuatro_recorridos :
    rampa 172 274 276 104801994320016776801017202255579 (some 273) = true ∧
    rampa 176 273 283 1275348555991458130974510974898539 (some 186) = true ∧
    rampa 203 323 325 19091253269907938124655860565708951057 (some 322) = true ∧
    rampa 204 324 327 25859095028148078844141123739348037467 (some 323) = true := by
  decide +kernel

/-- Consume un paso directo, usando la paridad del aditivo. -/
def palabra : Nat → Nat → Nat → Bool
  | 0, r, b => r == 0 && b == 0
  | h+1, r, b =>
    if b%2 == 0 then palabra h r (b/2) else
      match r with
      | 0 => false
      | r+1 => 3^r <= b && palabra h r ((b-3^r)/2)

def rival (t e j h r b : Nat) : Bool :=
  let s := t+2
  let c := 2^(e+2)-3
  r <= s && palabra h r b && (2^h*c) % 3^r == (2^(j-t)*b) % 3^r
    && 3^s*2^h < 3^r*2^j

theorem tres_rivales :
    rival 172 99 274 139 89 3257770333089611795216961424501960778351011 = true ∧
    rival 203 117 323 156 100 561049446898602047230326280788005116860196983761 = true ∧
    rival 204 117 324 157 101 1637476414529215425497113691341631506422501489523 = true := by
  decide +kernel

theorem tres_recorridos_largos :
    rampaVarios 401 639 641 13009743232387302187682594403798175172779072037327284394068736246387796121 [406,638] = true ∧
    rampaVarios 473 750 755 62965728750746815092676093241099908910288138944123073736345072897776359908383769122137 [530,749] = true ∧
    rampaVarios 540 858 861 20528888505343286856108321389962941589526693454671983269111134148670876307864598244249872274600091 [629,857] = true := by
  decide +kernel

theorem rival_en_540 :
    let b := 11920740611338971952912038037995336592080131598455141396604639574107332271734015254712907586963652824121179840181902579151953
    palabra 409 260 b = true ∧
    2^409*(2^317+3*2^89-9) % 3^260 = (2^318*b) % 3^260 ∧
    3^543*2^409 < 3^260*2^858 := by decide +kernel

end VicunasSegundoImpar

#print axioms VicunasSegundoImpar.cuatro_recorridos
#print axioms VicunasSegundoImpar.tres_rivales

#print axioms VicunasSegundoImpar.tres_recorridos_largos
#print axioms VicunasSegundoImpar.rival_en_540
