import CodexBFiltroDeOrigenes

/- Codex B · Se excluyen progresiones completas aplicando la prueba de
   pertenencia necesaria a la imagen de la fecha 16. En cada preimagen
   impar se consume una cifra ternaria. -/
namespace CodexBInversionTernaria
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBFiltroDeOrigenes (acepta prelim tablas posible necesaria)
open CodexBRutasDeRelevo (tres tercio)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y w h k i d r : ℕ}

theorem divisores : tablas.all (fun t=>decide (t.1∣3^18))=true := by decide +kernel

def descarta : ℕ → ℕ → ℕ → Bool
| 0,_,x => !posible x
| j+1,h,x => (decide (13≤h) && !acepta prelim (x%1594323)) ||
    (descarta j (h+1) x && descarta j (h+1) (x+3^h) && descarta j (h+1) (x+2*3^h))

def ajena (h x : ℕ) := descarta (18-h) h (x%3^h)

def ausente : ℕ → ℕ → ℕ → Bool
| 0,h,x => ajena h x
| d+1,h,x => decide (0<h) && (x%3==0 || (ajena h x && ausente d h (2*x) &&
    (x%3 != 2 || ausente d (h-1) ((2*x-1)/3))))

attribute [local irreducible] tablas prelim acepta posible
theorem prefijo (v : posible y=true) (e : y ≡ x [MOD 3^h]) (l : 13≤h) :
    acepta prelim (x%1594323)=true := by
  rw [posible,Bool.and_eq_true] at v
  rw [←show y%1594323=x%1594323 from e.of_dvd (pow_dvd_pow 3 l)]
  exact v.1

theorem transmite (v : posible y=true) (e : y ≡ x [MOD 3^h]) (l : 18≤h) :
    posible x=true := by
  have f := prefijo v e (by omega)
  rw [posible,Bool.and_eq_true,List.any_eq_true] at v ⊢
  obtain ⟨_,t,a,b⟩ := v
  have u := of_decide_eq_true (List.all_eq_true.mp divisores t a)
  refine ⟨f,t,a,?_⟩
  rwa [←show y%t.1=x%t.1 from e.of_dvd (u.trans (pow_dvd_pow 3 l))]

theorem elimina (c : descarta k h x=true) (l : x<3^h) (t : 18≤h+k)
    (v : posible y=true) (e : y ≡ x [MOD 3^h]) : False := by
  induction k generalizing x h with
  | zero =>
    rw [descarta,transmite v e t] at c
    contradiction
  | succ k ih =>
    rw [descarta,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',Bool.and_eq_true,Bool.and_eq_true] at c
    rcases c with ⟨a,b⟩|⟨⟨a,b⟩,g⟩
    · exact Bool.false_ne_true (b.symm.trans (prefijo v e a))
    have u : 18≤h+1+k := by omega
    rcases tres l e with f|f|f <;> rw [←pow_succ'] at f
    · exact ih a (by rw [pow_succ'];omega) u f
    · exact ih b (by rw [pow_succ'];omega) u f
    exact ih g (by rw [pow_succ'];omega) u f

theorem incompatible (c : ajena h x=true) (p : viajero w)
    (e : iterar 16 w ≡ x [MOD 3^h]) : False := by
  exact elimina (k:=18-h) (x:=x%3^h) c (Nat.mod_lt _ (by positivity)) (by omega)
    (necesaria p) (e.trans (Nat.mod_mod x _).symm)

theorem ninguno (p : viajero w) (u : i≤d)
    (g : iterar (16+i) w ≡ x [MOD 3^h]) (c : ausente d h x=true) : False := by
  induction d generalizing i x h with
  | zero =>
    rw [show i=0 by omega,add_zero] at g
    exact incompatible c p g
  | succ d ih =>
    rw [ausente,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at c
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.1.ne'
    rw [pow_succ'] at g
    have t : iterar (16+i) w%3=x%3 := g.of_dvd (dvd_mul_right _ _)
    have b := c.2.resolve_left (fun e=>CodexBUmbralDeVentanas.despues p
      (by omega : 0<16+i) (t.trans e))
    rw [Bool.and_eq_true,Bool.and_eq_true] at b
    cases i with
    | zero =>
      rw [←pow_succ'] at g
      exact incompatible b.1.1 p g
    | succ i =>
      let a := iterar (16+i) w
      rw [←Nat.add_assoc,sumar,iterar,iterar] at g
      change T a ≡ x [MOD 3*3^j] at g
      rcases Nat.mod_two_eq_zero_or_one a with m|m
      · have f := g.mul_left 2
        rw [show 2*T a=a by rw [T,ite_eq_left m];omega,←pow_succ'] at f
        exact ih (by omega : i≤d) f b.1.2
      have l : T a%3=2 := by rw [T,ite_eq_right (by omega)];omega
      have k : x%3=2 := (show x%3=T a%3 from g.symm.of_dvd (dvd_mul_right _ _)).trans l
      have f := (tercio g k).2
      rw [show (2*T a-1)/3=a by rw [T,ite_eq_right (by omega)];omega] at f
      have r := b.2
      rw [k] at r
      exact ih (by omega : i≤d) f r

end CodexBInversionTernaria
#print axioms CodexBInversionTernaria.ninguno
