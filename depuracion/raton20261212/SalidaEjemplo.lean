/- Ejemplo concreto del quinto salto aislado y los siete mínimos independientes. -/
import SalidaVentaja
namespace SalidaIndice
open FijoP SeparacionP Salidas SieteRelojes

def muestra : Nat := 14406528059446814648887815558145235181392332180697372922115454126414752025466260252566269658259939073559611092599191812695502719325761492669326381565940804367848757329551896120376033554034072443357179527626323053659430393728357082079379202217880749132250229051737757919698679402850770129796778843850138603085305853172726459467162810991616409078073893632514359746534851997888036668380986919497178158534563578227666168325419817817632705113762873773055109725562976485669895626447277887926378257362372451143490242848858498477849709912890145261889182856855518302961661

def reloj (d : Nat) := if d=5 then 1280 else if d=7 then 1869 else 1790

def Prueba (d : Nat) :=
  reloj d≤1869 ∧ 1≤reloj d ∧ Alineado (reloj d) 2 1 0 (grupo d) muestra ∧
    ¬Alineado (reloj d-1) 2 1 0 (grupo d) muestra

instance (d : Nat) : Decidable (Prueba d) := by unfold Prueba Alineado; infer_instance

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2000

theorem certificado : ∀ j : Fin 7, Prueba (j.val+1) := by decide +kernel
#print axioms certificado


theorem evaluar {r d : Nat} (hr : 1024≤r) (hd : 1≤d) (hu : d≤7)
    (hz : z r 1%2^1869=muestra) :
    Reune r 1 d (reloj d) ∧ ¬Reune r 1 d (reloj d-1) := by
  have hl := certificado ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hl
  obtain ⟨hs,_,ha,hb⟩ := hl
  have hc (h : Nat) (hh : h≤1869) : ∃ v, z r 1=muestra+2^h*v := by
    obtain ⟨u,he⟩ := Nat.pow_dvd_pow 2 hh
    refine ⟨u*(z r 1/2^1869),?_⟩
    rw [←Nat.mul_assoc,←he,←hz,Nat.mod_add_div]
  constructor
  · obtain ⟨v,hv⟩ := hc _ hs
    have hh := levantar ha v
    rw [←hv] at hh
    exact ⟨_,_,Nat.le_refl _,Nat.le_refl _,((FijoP.traducir hd hu r 1 _).mpr hh).1⟩
  intro he
  have h := ajustar (by decide) hd hu (by omega : reloj d-1≤815+2*r+2) he
  obtain ⟨v,hv⟩ := hc (reloj d-1) (by omega)
  rw [hv] at h
  exact hb (bajar h)

theorem ejemplo :
    ∃ a, a<1025+2^1867 ∧ ∀ j d, 1≤d → d≤7 →
      let r := a+2^1867*j
      Reune r 1 d (reloj d) ∧ ¬Reune r 1 d (reloj d-1) := by
  have he : z 1025 1%8=muestra%8 := by rw [ocho]; decide
  obtain ⟨i,hi,h⟩ := clase (t:=1) (r:=1025) (k:=1866) (by decide) (by decide) (by decide) he
  refine ⟨1025+2*i,by omega,?_⟩
  intro j d hd hu r
  apply evaluar (by unfold r; omega) hd hu
  unfold r
  rw [show 1025+2*i+2^1867*j=1025+2*(i+2^1866*j) by omega]
  exact h j

#print axioms evaluar
#print axioms ejemplo
end SalidaIndice
