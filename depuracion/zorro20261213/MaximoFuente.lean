/- Construir un código que alcanza la cota. Consecuencia universal
   para el plazo de seis quintos. -/
import TechoFuente
namespace MaximoFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open RelojFuente InduccionImpares ComponenteTerminal SumideroTerminal TechoFuente

def Realiza (h d : Nat) := ∃ s l n, Indice s l ∧ Fuente n s ∧ Reloj s n d ∧
  codigo l/2<2^(h+1)

variable {s l n d h v H : Nat}

theorem construir (o : v%2=1) (a : 2^(d+2)*v%3=2) (u : 3^(d+2)*v%4=3)
    (b : 2^(d+2)*v≤6*2^(h+1) ∨
         (2^(d+2)*v%27=14 ∧ 2^(d+2)*v≤54*2^(h+1))) : Realiza h d := by
  let s := 2^(d+2)*v-1
  let l := s/6
  have m : (2^(d+2)*v)%4=0 := by
    rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc]
    omega
  have e : s+1=2^(d+2)*v := by unfold s; omega
  have f : FinImpar s (3^(d+2)*v) := ⟨d+2,v,e,o,rfl⟩
  have t : Terminal s := (clase (by omega)).mpr (Or.inr ⟨by omega,_,f,u⟩)
  obtain ⟨n,p⟩ := corresponde (by omega) t (by omega)
  have y := TerminalesHuella.unico (FuenteTerminal.valor p).1 f
  refine ⟨s,l,n,⟨by omega,t,Or.inr (by unfold l; omega)⟩,p,⟨v,e,o,y⟩,?_⟩
  unfold codigo l
  split <;> omega

def residuos (r : Nat) : Bool :=
  decide ((r%2=1 → 2^(r+2)%27%3=2 ∧ 3^(r+2)%4=3) ∧
    (r=15 → 2^(r+2)%27=14) ∧
    (r=2 → 2^(r+2)*11%27=14 ∧ 3^(r+2)*11%4=3))

theorem casos (d : Nat) :
    (d%2=1 → 2^(d+2)*1%3=2 ∧ 3^(d+2)*1%4=3) ∧
    (d%18=15 → 2^(d+2)*1%27=14) ∧
    (d%18=2 → 2^(d+2)*11%27=14 ∧ 3^(d+2)*11%4=3) := by
  have z : (List.range 18).all residuos=true := by decide +kernel
  have t := List.all_eq_true.mp z (d%18) (List.mem_range.mpr (by omega))
  unfold residuos at t
  rw [decide_eq_true_eq] at t
  have y := periodo (b:=1) (a:=2) (m:=27) (by decide) d
  have x := periodo (b:=1) (a:=3) (m:=4) (by decide) d
  rw [periodo (b:=11) (a:=2) (m:=27) (by decide) d,
      periodo (b:=11) (a:=3) (m:=4) (by decide) d]
  simp only [Nat.mul_one] at *
  omega

theorem cota {j : Nat} (p : d≤h+j) (v : Nat) :
    2^(d+2)*v≤(2^(j+1)*v)*2^(h+1) := by
  rw [Nat.mul_comm _ (2^(h+1)),←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) (by omega))

theorem alcanza (h : Nat) : Realiza h (maximo h) := by
  generalize e : maximo h=d
  unfold maximo at e
  have p : (d%2=1 ∧ d≤h+1) ∨ (d%18=15 ∧ d≤h+4) ∨ (d%18=2 ∧ d=h+1) := by
    repeat' first | split at e | omega
  obtain ⟨r,t,u⟩ := casos d
  rcases p with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have := cota b 1
    exact construir (by decide) (r a).1 (r a).2 (Or.inl (by omega))
  · have := cota b 1
    exact construir (by decide) (r (by omega)).1 (r (by omega)).2
      (Or.inr ⟨t a,by omega⟩)
  have := cota (j:=1) (h:=h) (d:=d) (by omega) 11
  obtain ⟨w,f⟩ := u a
  exact construir (by decide) (by omega) f (Or.inr ⟨w,by omega⟩)

theorem plazo (h : Nat) : maximo h≤6*h/5 ↔
    h≠0 ∧ h≠1 ∧ h≠2 ∧ h≠4 ∧ h≠11 ∧ h≠12 := by
  unfold maximo
  repeat' first | split | omega

theorem activa (q : Indice s l) (p : Fuente n s) (g : codigo l/2<2^(h+1))
    (b : maximo h≤H) : Usado (2^(h+1)) H (24*n+17) := by
  obtain ⟨d,r⟩ := reloj p
  obtain ⟨i,u,w⟩ := (exacto q r).mpr (Nat.le_trans (techo q r g) b)
  refine ⟨_,i,⟨codigo l/2,g,?_⟩,u,w⟩
  unfold codigo
  split
  · exact Or.inr (by omega)
  exact Or.inl (by omega)

theorem exterior {e : Nat → Nat} (g : 13≤h) (b : 6*h/5≤H) (q : Indice s l)
    (r : s≠1) (u : SinFlecha (2^(h+1)) H e s) :
    2^(h+1)≤l ∧ (l%9=2 → 9*2^(h+1)+2≤l) := by
  obtain ⟨n,p⟩ := corresponde q.1 q.2.1 r
  have w : ¬codigo l/2<2^(h+1) := fun z => (ausencia e p).mp u
    (activa q p z (Nat.le_trans ((plazo h).mpr (by omega)) b))
  unfold codigo at w
  split at w <;> omega

#print axioms construir
#print axioms alcanza
#print axioms plazo
#print axioms activa
#print axioms exterior
end MaximoFuente
