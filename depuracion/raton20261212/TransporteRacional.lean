/- El resto afín de dos palabras transporta una fracción en cada retorno al mismo peso. -/
import FraccionMitades
import PrimeraCamaleonas
namespace Camaleonas
open Salidas TresUnos

def terminoAfin : Palabra → Nat
  | [] => 0
  | d::w => (if d then 3^(w.count true) else 0) + 2*terminoAfin w

theorem afin_bits (l x : Nat) :
    2^l*iterar l x=3^((bits l x).count true)*x+terminoAfin (bits l x) := by
  induction l generalizing x with
  | zero => simp [bits,terminoAfin,iterar]
  | succ l ih =>
    rw [Nat.pow_succ',iterar,Nat.mul_assoc,ih,bits,terminoAfin,List.count_cons]
    by_cases he : x%2=0
    · have ha : bit x=false := by simp [bit,he]
      have hb : 2*T x=x := by unfold T; rw [if_pos he]; omega
      simp only [ha,show (false == true)=false by rfl,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.zero_add,
        Nat.mul_add,Nat.mul_left_comm 2 (3^_),hb]
    · have ha : bit x=true := by simp [bit]; omega
      have hb : 2*T x=3*x+1 := by unfold T; rw [if_neg he]; omega
      simp only [ha,show (true == true)=true by rfl,↓reduceIte,Nat.pow_succ,Nat.mul_add,Nat.mul_left_comm 2 (3^_),hb]
      grind

theorem afin_juntar (u v : Palabra) :
    terminoAfin (u++v) = 3^(v.count true)*terminoAfin u + 2^u.length*terminoAfin v := by
  induction u with
  | nil => simp [terminoAfin]
  | cons d u ih =>
    simp only [List.cons_append,terminoAfin,List.count_append,Nat.pow_add,ih,
      List.length_cons,Nat.pow_succ]
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> grind

def Traslada (b : Nat) (a c : Int) (u v : Palabra) :=
  u.length=v.length ∧ u.count true=v.count true ∧
  (3:Int)^(u.count true)*a + b*((terminoAfin u:Int)-terminoAfin v) = 2^u.length*c

instance (b : Nat) (a c : Int) (u v : Palabra) : Decidable (Traslada b a c u v) := by
  unfold Traslada; infer_instance

theorem unir_traslados {b : Nat} {a c d : Int} {u v w z : Palabra}
    (hu : Traslada b a c u v) (hw : Traslada b c d w z) : Traslada b a d (u++w) (v++z) := by
  obtain ⟨hl,hp,ha⟩ := hu
  obtain ⟨hl',hp',hc⟩ := hw
  refine ⟨by simp [hl,hl'],by simp [hp,hp'],?_⟩
  rw [afin_juntar,afin_juntar,←hp',←hl,List.count_append,List.length_append,
    Int.pow_add,Int.pow_add]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,
    show ((3:Nat):Int)=3 by rfl]
  have h₁ := congrArg (fun i => (3:Int)^(w.count true)*i) ha
  have h₂ := congrArg (fun i => (2:Int)^u.length*i) hc
  grind

theorem trasladar_diferencia {l b x y : Nat} {a c : Int}
    (hu : Traslada b a c (bits l x) (bits l y)) :
    (2:Int)^l * (b*((iterar l x:Int)-iterar l y)-c) =
      3^((bits l x).count true)*(b*((x:Int)-y)-a) := by
  obtain ⟨_,hp,he⟩ := hu
  rw [bits_largo] at he
  have hx := congrArg (fun n : Nat => (n:Int)) (afin_bits l x)
  have hy := congrArg (fun n : Nat => (n:Int)) (afin_bits l y)
  rw [←hp] at hy
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,show ((2:Nat):Int)=2 by rfl,
    show ((3:Nat):Int)=3 by rfl] at hx hy
  have h₁ := congrArg (fun i => (b:Int)*i) hx
  have h₂ := congrArg (fun i => (b:Int)*i) hy
  grind

theorem separador_traslado {l b x y r : Nat} {a c : Int}
    (hb : 0<b) (hr : b≤2^r) (ha : a.natAbs≤2^r) (hf : ¬(b:Int) ∣ a)
    (hu : Traslada b a c (bits l x) (bits l y)) : Separador l r x y := by
  refine ⟨a,b,hb,hr,ha,fun he => hf ⟨_,he.symm⟩,?_⟩
  have hd := Int.natAbs_dvd_natAbs.mpr
    (show (2:Int)^l ∣ (3:Int)^((bits l x).count true)*(b*((x:Int)-y)-a) from
      ⟨_,(trasladar_diferencia hu).symm⟩)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at hd
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow]
  exact (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hd

theorem racional_por_palabras {l j x b r : Nat} {a c : Int}
    (hb : 0<b) (hr : b≤2^r) (ha : a.natAbs≤2^r) (hf : ¬(b:Int) ∣ a)
    (hl : l≤j/2) (hm : 5*(2*(j/2-l)+r)≤2*(j/2))
    (hu : Traslada b a c (bits l x) (bits l (iterar (j/2) x))) : Racional j x := by
  have hp := hu.2.1
  rw [(contar _ _).1,(contar _ _).1] at hp
  have he (z : Nat) : peso l z≤peso (j/2) z ∧ peso (j/2) z≤peso l z+(j/2-l) := by
    have hh := InicioTernario.peso_suma l (j/2-l) z
    rw [Nat.add_sub_of_le hl] at hh
    have := Dirigir.peso_le (j/2-l) (iterar l z)
    omega
  have := partir_peso j x
  have := he x
  have := he (iterar (j/2) x)
  exact ⟨l,r,j/2-l,hl,by omega,by omega,separador_traslado hb hr ha hf hu⟩

#print axioms afin_bits
#print axioms unir_traslados
#print axioms trasladar_diferencia
#print axioms racional_por_palabras
end Camaleonas
