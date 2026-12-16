/- Ejemplo de diez primeras visitas, para duración mínima 28.
   No se presupone ni se exige ausencia de apoyo por huellas. -/
import CadenaEnlace
import PuertosHuella
namespace DiezEnlaces
open Salidas PuertosHuella CadenaEnlace

def N := 2^398
def x (k : Nat) := 9*k+2
def k0 := 1251580863270550025674762368757080203327253044558266681651422509433437229945831403748614368486323441274201451483136087381
def k1 := 1143080114729726019138359649248769655282561665095554775634719883329673278223780656760192172037880140469634400880506000725
def k2 := 1043985400412816412596123379525844142258063929347027416082499707955459672446447146099897781649368689805120532065285395797
def k3 := 953481302168229741837494256184990668676437927286950632436264090853375717358360205312167065996493480400901695543740552533
def k4 := 870823091228031508933318791810199301248767521755659412718455200326162596038072300649789195478736623581515430857173980501
def k5 := 795330600077300966762899567023726566888442080758906445804161932780155465836198246692738151660957003379675175711812179285
def k6 := 726382625577026094712197055413034223975937539637066515087928086078688204454167868517284020918333381444786243026317301077
def k7 := 708438302931509369207074697217152386139747463584460765843465906091542009474332646497569040489754166642693516067591247189
def k8 := 690937271058470322433772433634531123969774415946073808308861227728961222765649728153772626403573686034062715894212416853
def k9 := 673868579045308586438085090906434091922221439273202113152395439455001364510367257871898503371574427373680809902091883861
def k10 := 657221546507244867944623932377732638762596235688681537811381817224726707373181798784016623162058090769406613342151132962

def antes (k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | j+1, z => if Puerto k z then false else antes k j (T z)

theorem primera {k j a : Nat} (e : antes k j a=true) :
    ∀ i, i<j → ¬Puerto k (iterar i a) := by
  induction j generalizing a with
  | zero => intro i h; omega
  | succ j ih =>
    rw [antes] at e
    split at e
    · contradiction
    next p =>
      intro i h
      cases i with
      | zero => exact p
      | succ i => rw [abrir]; exact ih e i (by omega)

def Visita (k m i : Nat) := N≤m ∧ m<k ∧ k<2*N ∧
    iterar i (x k)=x m ∧ ∀ d, d<i → ¬Puerto k (iterar d (x k))

theorem visita {k m i : Nat}
    (p : N≤m ∧ m<k ∧ k<2*N ∧ iterar i (x k)=x m ∧ antes k i (x k)=true) :
    Visita k m i :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,primera p.2.2.2.2⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem v0 : Visita k0 k1 35 := visita (by decide +kernel)
theorem v1 : Visita k1 k2 35 := visita (by decide +kernel)
theorem v2 : Visita k2 k3 35 := visita (by decide +kernel)
theorem v3 : Visita k3 k4 35 := visita (by decide +kernel)
theorem v4 : Visita k4 k5 35 := visita (by decide +kernel)
theorem v5 : Visita k5 k6 35 := visita (by decide +kernel)
theorem v6 : Visita k6 k7 46 := visita (by decide +kernel)
theorem v7 : Visita k7 k8 46 := visita (by decide +kernel)
theorem v8 : Visita k8 k9 46 := visita (by decide +kernel)
theorem v9 : Visita k9 k10 46 := visita (by decide +kernel)

theorem diez : Ruta N k0 (x k0) 0 k10 (x k10) 0 10 394 6 4 := by
  have z : Ruta N k10 (x k10) 0 k10 (x k10) 0 0 0 0 0 :=
    .fin (Or.inl ⟨rfl,rfl⟩) v9.1 (by decide +kernel)
  have r9 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v9.2.1 v9.2.2.1 v9.2.2.2.1
    (by decide) z
  have r8 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v8.2.1 v8.2.2.1 v8.2.2.2.1
    (by decide) r9
  have r7 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v7.2.1 v7.2.2.1 v7.2.2.2.1
    (by decide) r8
  have r6 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v6.2.1 v6.2.2.1 v6.2.2.2.1
    (by decide) r7
  have r5 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v5.2.1 v5.2.2.1 v5.2.2.2.1
    (by decide) r6
  have r4 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v4.2.1 v4.2.2.1 v4.2.2.2.1
    (by decide) r5
  have r3 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v3.2.1 v3.2.2.1 v3.2.2.2.1
    (by decide) r4
  have r2 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v2.2.1 v2.2.2.1 v2.2.2.2.1
    (by decide) r3
  have r1 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by decide) r2
  have r0 := Ruta.paso (e:=0) (Or.inl ⟨rfl,rfl⟩) v0.2.1 v0.2.2.1 v0.2.2.2.1
    (by decide) r1
  exact r0

#print axioms primera
#print axioms diez
end DiezEnlaces
