/- En la quinta base se separan los dos valores posibles del bit 54.
   El visitante usa dos pasos o ninguno según la paridad del parámetro. -/
import CincuentaPeso
namespace ParidadesVentanas
open Salidas TresUnos HuellaPrefijo VecinasPrefijo InduccionVecinas InduccionTresClases

def par (t : Nat) := 119863381+2^55*t
def impar (t : Nat) := 18014398629345365+2^55*t
def sitio (t : Nat) := 16833933377+5059980462358093824*t
def otro (t : Nat) := 600378545182767785+1200757082375992968*t
def destino (t : Nat) := 65757552+19765548681086304*t
def segundo (t : Nat) := 8338590905316219+16677181699666569*t
def punto (t : Nat) := 1331590433+400252360791997656*t

theorem valores (t : Nat) :
    iterar 42 (9*par t+2)=sitio t ∧ iterar 42 (81*par t+20)=sitio t := by
  have v : iterar 42 (9*119863381+2)=16833933377 ∧ peso 42 (9*119863381+2)=29 ∧
    iterar 42 (81*119863381+20)=16833933377 ∧ peso 42 (81*119863381+20)=27 :=
    by decide +kernel
  rw [show 9*par t+2=9*119863381+2+2^42*(73728*t) by unfold par; omega,
      show 81*par t+20=81*119863381+20+2^42*(663552*t) by unfold par; omega,
      trasladar,trasladar,v.1,v.2.1,v.2.2.1,v.2.2.2]
  unfold sitio
  constructor <;> omega

theorem valoresImpar (t : Nat) :
    iterar 52 (9*impar t+2)=otro t ∧ iterar 52 (81*impar t+20)=otro t := by
  have v : iterar 52 (9*18014398629345365+2)=600378545182767785 ∧
      peso 52 (9*18014398629345365+2)=34 ∧
      iterar 52 (81*18014398629345365+20)=600378545182767785 ∧
      peso 52 (81*18014398629345365+20)=32 := by decide +kernel
  rw [show 9*impar t+2=9*18014398629345365+2+2^52*(72*t) by unfold impar; omega,
      show 81*impar t+20=81*18014398629345365+20+2^52*(648*t) by unfold impar; omega,
      trasladar,trasladar,v.1,v.2.1,v.2.2.1,v.2.2.2]
  unfold otro
  constructor <;> omega

private theorem d {a b : Nat} (g : 1<a) (l : 4*b=3*a+1) : Baja a b :=
  Or.inr (Or.inl ⟨g,by omega,l⟩)

private theorem v {a b : Nat} (h : a%8=5 ∨ a%32=23) (l : b=a/2) : Baja a b := by
  refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,l,?_⟩))
  rcases h with h|h
  · exact ⟨3*((a+1)/2),⟨1,(a+1)/2,by omega,by omega,rfl⟩,by omega⟩
  exact ⟨27*((a+1)/8),⟨3,(a+1)/8,by omega,by omega,rfl⟩,by omega⟩

private theorem finalImpar {a b : Nat} (h : a%2=1) (l : 2*b=3*a+1) : Desde a b :=
  ⟨0,a,.fin _,Or.inr (Or.inl ⟨h,by unfold T; split <;> omega⟩)⟩

theorem camino (t : Nat) : Desde (sitio t) (punto t) := by
  unfold sitio punto
  refine bajar (b:=12625450033+3794985346768570368*t) (d (by omega) (by omega)) ?_
  refine bajar (b:=9469087525+2846239010076427776*t) (d (by omega) (by omega)) ?_
  refine bajar (b:=4734543762+1423119505038213888*t) (v (by omega) (by omega)) ?_
  refine bajar (b:=2367271881+711559752519106944*t) (Or.inl ⟨by omega,by omega⟩) ?_
  refine bajar (b:=1775453911+533669814389330208*t) (d (by omega) (by omega)) ?_
  refine bajar (b:=887726955+266834907194665104*t) (v (by omega) (by omega)) ?_
  exact finalImpar (by omega) (by omega)

theorem caminoImpar (t : Nat) : Desde (otro t) (81*segundo t+20) := by
  unfold otro segundo
  refine bajar (b:=450283908887075839+900567811781994726*t) (d (by omega) (by omega)) ?_
  exact finalImpar (by omega) (by omega)

theorem dos (t : Nat) {H : Nat} (l : 42≤H) : Completa (par t) H := by
  have a : ∀ z, iterar 42 z=sitio t → Apoyada (par t) H z := by
    intro z e
    refine ⟨destino t,81*destino t+20,by unfold destino par; omega,Or.inr rfl,punto t,
      ⟨42,l,by rw [e]; exact camino t⟩,2,by omega,?_⟩
    rw [show 81*destino t+20=4*punto t by unfold destino punto; omega,
        iterar,paso (2*punto t) (Or.inl (by omega)),iterar,paso (punto t) (Or.inl rfl)]
    exact base _
  exact Or.inl ⟨a _ (valores t).1,a _ (valores t).2⟩

theorem dosImpar (t : Nat) {H : Nat} (l : 52≤H) : Completa (impar t) H := by
  have a : ∀ z, iterar 52 z=otro t → Apoyada (impar t) H z := by
    intro z e
    exact ⟨segundo t,81*segundo t+20,by unfold segundo impar; omega,Or.inr rfl,81*segundo t+20,
      ⟨52,l,by rw [e]; exact caminoImpar t⟩,0,by omega,base _⟩
  exact Or.inl ⟨a _ (valoresImpar t).1,a _ (valoresImpar t).2⟩

theorem uniforme (t : Nat) (g : 0<t) :
    Completa (119863381+2^54*t) (plazo (119863381+2^54*t)) := by
  let k := 119863381+2^54*t
  have q : 2^54≤k := by unfold k; omega
  have p := (Nat.le_log2 (by omega)).mpr q
  have u := Nat.le_max_right 20 k.log2
  have h : 52≤plazo k := by unfold plazo altura; omega
  change Completa k (plazo k)
  by_cases e : t%2=0
  · rw [show k=par (t/2) by unfold par k; omega] at h ⊢
    exact dos _ (by omega)
  rw [show k=impar (t/2) by unfold impar k; omega] at h ⊢
  exact dosImpar _ h

#print axioms valores
#print axioms valoresImpar
#print axioms camino
#print axioms caminoImpar
#print axioms uniforme
end ParidadesVentanas
