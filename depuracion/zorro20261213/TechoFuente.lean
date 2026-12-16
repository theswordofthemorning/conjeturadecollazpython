/- Cota óptima para todos los relojes propios de un nivel.
   El exceso sobre h depende de h módulo 18. -/
import RelojFuente
namespace TechoFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open RelojFuente InduccionImpares ComponenteTerminal SumideroTerminal

def maximo (h : Nat) :=
  if h%18=11 then h+4 else if h%18=12 then h+3 else
  if h%18=13 then h+2 else if h%2=0 ∨ h%18=1 then h+1 else h

variable {s n l d v h L H : Nat}

theorem periodo {a b m : Nat} (p : a^18%m=1) (d : Nat) :
    a^(d+2)*b%m=a^(d%18+2)*b%m := by
  have e : (a^18)^(d/18)%m=1%m := by
    rw [Nat.pow_mod,p,Nat.one_pow]
  calc
    _ = (a^18)^(d/18)*(a^(d%18+2)*b)%m := by
      rw [←Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_add,show 18*(d/18)+(d%18+2)=d+2 by omega]
    _ = _ := by rw [Nat.mul_mod,e,←Nat.mul_mod,Nat.one_mul]

def prueba (u v : Nat) : Bool :=
  decide (v%2=1 → 3^(u+2)*v%4=3 →
    (v=1 ∨ (v≤6 ∧ 2^(u+2)*v%27=7) ∨ 2^(u+2)*v%27=14) →
    (u%2=1 ∨ u=2) ∧
    ((v≤3 ∧ 2^(u+2)*v%27=7 ∨ v≤6 ∧ 2^(u+2)*v%27=14) → u=15))

theorem tabla (u v : Nat) (a : u<18) (b : v<14) : prueba u v=true := by
  have t : (List.range 18).all (fun i => (List.range 14).all (prueba i))=true := by
    decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp t u (List.mem_range.mpr a)) v (List.mem_range.mpr b)

theorem escala {c j : Nat} (p : h+j≤d) (q : 2^(d+2)*v≤c*2^(h+1)) :
    2^(j+1)*v≤c := by
  have r := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : h+1+(j+1)≤d+2))
  rw [Nat.pow_add,Nat.mul_assoc] at r
  rw [Nat.mul_comm c] at q
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans r q) (Nat.two_pow_pos _)

theorem techo (q : Indice s l) (p : Reloj s n d) (g : codigo l/2<2^(h+1)) :
    d≤maximo h := by
  by_cases b : d≤h
  · unfold maximo; repeat' first | split | omega
  obtain ⟨v,e,o,y⟩ := p
  have u := q.2.2
  have casos : s+1≤6*2^(h+1) ∨
      (s+1≤27*2^(h+1) ∧ (s+1)%27=7) ∨
      (s+1≤54*2^(h+1) ∧ (s+1)%27=14) := by
    unfold codigo at g
    split at g <;> omega
  rw [e,periodo (a:=2) (m:=27) (by decide) d] at casos
  have t : 2^(d+2)*v≤54*2^(h+1) := by omega
  have a := escala (j:=1) (by omega) t
  have limite : d≤h+4 := by
    by_cases f : h+5≤d
    · have := escala f t
      omega
    omega
  have y' : 3^(d%18+2)*v%4=3 := by
    rw [←periodo (a:=3) (m:=4) (by decide) d]
    omega
  have z := tabla (d%18) v (by omega) (by omega)
  unfold prueba at z
  rw [decide_eq_true_eq] at z
  have r := z o y' (by
    rcases casos with c|⟨c,m⟩|⟨c,m⟩
    · have := escala (j:=1) (h:=h) (by omega) c
      omega
    · have := escala (j:=1) (h:=h) (by omega) c
      omega
    omega)
  have largo : h+2≤d → d%18=15 := by
    intro f
    apply r.2
    rcases casos with c|⟨c,m⟩|⟨c,m⟩ <;> have := escala f c <;> omega
  have := r.1
  unfold maximo
  repeat' first | split | omega

#print axioms tabla
#print axioms techo
end TechoFuente
