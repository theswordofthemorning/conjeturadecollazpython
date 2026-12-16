/- Las dos ramas desde 8q+5 se deciden con el mismo final impar. -/
import MinimosVentanas
namespace ComunesVentanas
open Salidas TresUnos RaicesGrafo HuellaPrefijo VecinasPrefijo InduccionTresClases InduccionVecinas

theorem finales (q : Nat) : ∃ F, FinImpar (3*q+2) F ∧ FinImpar (2*q+1) F ∧ F%2=1 := by
  obtain ⟨_,⟨r,u,h,o,rfl⟩,p⟩ := existe q
  refine ⟨3*(3^r*u),⟨r,3*u,?_,by omega,?_⟩,⟨r+1,u,?_,o,?_⟩,by omega⟩
  · rw [Nat.mul_left_comm,← h]
    omega
  · rw [Nat.mul_left_comm]
  · rw [Nat.pow_succ',Nat.mul_assoc,← h]
    omega
  rw [Nat.pow_succ',Nat.mul_assoc]

private theorem d {a b : Nat} (g : 1<a) (l : 4*b=3*a+1) : Baja a b :=
  Or.inr (Or.inl ⟨g,by omega,l⟩)

private theorem v {a b : Nat} (e : a=2*b+1) (g : 1<a)
    {F : Nat} (h : FinImpar a F) (l : F%4=1) : Baja a b :=
  Or.inr (Or.inr (Or.inr ⟨g,by omega,by omega,F,h,l⟩))

theorem salida {k q : Nat} (p : q%27=16) (g : 3*q+1<2*(9*k+2)) :
    ∃ l w, l<k ∧ Lado l w ∧ Desde (8*q+5) w := by
  obtain ⟨F,a,b,c⟩ := finales q
  by_cases e : F%4=3
  · refine ⟨(6*q+5)/81,6*q+5,by omega,Or.inr (by omega),?_⟩
    refine bajar (b:=6*q+4) (d (by omega) (by omega)) ?_
    refine bajar (b:=3*q+2) (Or.inl ⟨by omega,by omega⟩) ?_
    exact ⟨0,_,.fin _,Or.inr (Or.inr ⟨by omega,F,a,e⟩)⟩
  have s : ∃ w, Desde q w ∧ w%9=2 ∧ w<9*k+2 := by
    by_cases t : q%2=0
    · obtain ⟨w,j,h,o⟩ := anterior (z:=q/2) (by omega)
      exact ⟨w,bajar (Or.inl ⟨t,rfl⟩) j,h,by omega⟩
    exact ⟨T q,⟨0,q,.fin _,Or.inr (Or.inl ⟨by omega,rfl⟩)⟩,
      by unfold T; split <;> omega,by unfold T; split <;> omega⟩
  obtain ⟨w,j,h,o⟩ := s
  refine ⟨w/9,w,by omega,Or.inl (by omega),?_⟩
  have r : FinImpar (8*q+5) (3*(4*q+3)) :=
    ⟨1,4*q+3,by omega,by omega,rfl⟩
  refine bajar (b:=4*q+2) (v (by omega) (by omega) r (by omega)) ?_
  exact bajar (b:=2*q+1) (Or.inl ⟨by omega,by omega⟩)
    (bajar (v rfl (by omega) b (by omega)) j)
#print axioms finales
#print axioms salida

def baseK (t : Nat) := 604731407530069+2^129*t
def lugar (t : Nat) := 100868295439783385+113517180990217669106751905438502372557568*t
def resto (t : Nat) := 3546151011554884+3990838394187339929534246675572349035227*t

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
theorem imagen (t : Nat) :
    iterar 121 (9*baseK t+2)=lugar t ∧ iterar 121 (81*baseK t+20)=lugar t := by
  have e : iterar 121 (9*604731407530069+2)=100868295439783385 ∧
      peso 121 (9*604731407530069+2)=79 ∧
      iterar 121 (81*604731407530069+20)=100868295439783385 ∧
      peso 121 (81*604731407530069+20)=77 := by decide +kernel
  rw [show 9*baseK t+2=9*604731407530069+2+2^121*(2304*t) by unfold baseK; omega,
      show 81*baseK t+20=81*604731407530069+20+2^121*(20736*t) by unfold baseK; omega,
      trasladar,trasladar,e.1,e.2.1,e.2.2.1,e.2.2.2]
  unfold lugar
  constructor <;> omega

theorem encadenar (t : Nat) : ∃ l w, l<baseK t ∧ Lado l w ∧ Desde (lugar t) w := by
  obtain ⟨l,w,g,h,s⟩ := salida (k:=baseK t) (q:=resto t)
    (by unfold resto; omega) (by unfold resto baseK; omega)
  refine ⟨l,w,g,h,?_⟩
  let a := 75651221579837539+85137885742663251830063929078876779418176*t
  have u : FinImpar a (9*((a+1)/4)) :=
    ⟨2,(a+1)/4,by unfold a; omega,by unfold a; omega,rfl⟩
  refine bajar (b:=a) (d (by unfold lugar; omega) (by unfold lugar a; omega)) ?_
  refine bajar (b:=a/2) (v (by unfold a; omega) (by unfold a; omega) u (by unfold a; omega)) ?_
  exact bajar (d (by unfold a; omega) (by unfold a resto; omega)) s

theorem dos (t : Nat) {H : Nat} (h : 121≤H) :
    Apoyada (baseK t) H (9*baseK t+2) ∧ Apoyada (baseK t) H (81*baseK t+20) := by
  obtain ⟨l,w,g,p,s⟩ := encadenar t
  have r : ∀ a, iterar 121 a=lugar t → Apoyada (baseK t) H a := by
    intro a e
    exact ⟨l,w,g,p,w,⟨121,h,by rw [e]; exact s⟩,0,by omega,base _⟩
  exact ⟨r _ (imagen t).1,r _ (imagen t).2⟩

theorem uniforme : MinimosVentanas.Todos 604731407530069 129 := by
  intro t p
  have l : 2^129≤baseK t := by unfold baseK; omega
  have a := (Nat.le_log2 (by omega)).mpr l
  have g := Nat.le_max_right 20 (baseK t).log2
  change Completa (baseK t) (plazo (baseK t))
  exact Or.inl (dos t (by unfold plazo altura; omega))

#print axioms imagen
#print axioms encadenar
#print axioms dos
#print axioms uniforme
end ComunesVentanas
