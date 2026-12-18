import DesplazaCuatro

/-! En el primer tramo el candidato sólo depende de n.
Después se permite conocer el sitio final y su peso. -/
namespace RedondeoCuatro
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares DesplazaCuatro
set_option maxHeartbeats 10000000

def inicio (n : Nat) := (8*n+45)/81
def llegada (n h : Nat) := 2^(h+4)*(iterar h n+1)/(18*3^(peso h n+2))

def Sirve (n h k : Nat) :=
  0<8*k-1 ∧ 8*k-1<n ∧ iterar (h+6) (8*k-1)=iterar h n ∧
    peso (h+6) (8*k-1)=peso h n+4

def Predice (n h : Nat) :=
  Llega n h 4 → ¬ Llega n h 2 →
    Sirve n h (llegada n h) ∧ (h≤32 → Sirve n h (inicio n))

def normal : Credito := fun e =>
  [0,445,841,1193,1662,2079,2449,2943,3382,3772,4119,4581][e]?.getD 0

theorem topes :
    dentro 1 1 32 0 normal=true ∧
    (List.range 67).all (fun j => (List.range (j+1)).all fun r =>
      decide ((j≤32 → normal (j-r)≤4581) ∧
        (100*9*2^j≤101*16*3^r → rival (j-r)≤160160 ∧
          (j≤36 → rival (j-r)≤87296))))=true := by decide +kernel

variable {n h k u : Nat}

theorem divisiones (s : 100*(peso h n+1)≤n) (an : Alto n h n)
    (eq : iterar (h+4) u=iterar h n) (p : peso (h+4) u=peso h n+2)
    (su : Alto n (h+4) u) (c : (u+1)%9=0) :
    ∃ k, u+1=18*k ∧ Sirve n h k := by
  have c1 : 3^peso (h+4) u=9*3^peso h n := by rw [p,Nat.pow_add,Nat.mul_comm]
  have c2 : 2^(h+4)=16*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  have r := piso s an su eq c1 c2 (i:=1) (by omega)
  have impar : u%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one u with z|z
    · simp [peso,z] at r
    exact z
  let k := (u+1)/18
  have ek : u+1=18*k := by unfold k; omega
  have rk : 0<k := by omega
  have v := Precio.inferior (h+4) u
  rw [eq,c1,c2] at v
  have g := superior an (by omega)
  rw [Nat.mul_assoc] at v
  have q : 9*u≤16*(n+peso h n) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=peso h n))
    calc
      _ = 9*(3^peso h n*u) := by ac_rfl
      _ ≤ 16*2^h*iterar h n := v
      _ = 16*(2^h*iterar h n) := by ac_rfl
      _ ≤ 16*(3^peso h n*(n+peso h n)) := Nat.mul_le_mul_left _ g
      _ = _ := by ac_rfl
  have a : (8*k-1)%2=1 := by omega
  have t : T (8*k-1)=12*k-1 := by unfold T; rw [if_neg (by omega)]; omega
  have b : (12*k-1)%2=1 := by omega
  have t' : T (12*k-1)=u := by unfold T; rw [if_neg (by omega)]; omega
  refine ⟨k,ek,by omega,by omega,?_,?_⟩
  · rw [show h+6=2+(h+4) by omega,sumar]
    have z : iterar 2 (8*k-1)=u := by simp [iterar,t,t']
    rw [z,eq]
  rw [show h+6=2+(h+4) by omega,junta]
  have z : iterar 2 (8*k-1)=u := by simp [iterar,t,t']
  have w : peso 2 (8*k-1)=2 := by simp [peso,a,t,b]
  rw [z,p,w]
  omega


theorem limite (t : h≤62) (s : 100*(peso h n+1)≤n) (an : Alto n h n)
    (eq : iterar (h+4) u=iterar h n) (p : peso (h+4) u=peso h n+2)
    (su : Alto n (h+4) u) (ek : u+1=18*k) :
    llegada n h=k ∧ (h≤32 → inicio n=k) := by
  have c1 : 3^peso (h+4) u=9*3^peso h n := by rw [p,Nat.pow_add,Nat.mul_comm]
  have c2 : 2^(h+4)=16*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  have g {i : Nat} (hi : i≤h+4) := piso s an su eq c1 c2 hi
  have eu := extender cotas.2.1 (show h+4≤120 by omega) (s:=0) (by omega)
    (by simp [Cuenta,iterar,peso]) (fun i hi => g hi) (by omega)
  have a := List.all_eq_true.mp topes.2 (h+4) (List.mem_range.mpr (by omega))
  have f := (of_decide_eq_true (List.all_eq_true.mp a (peso (h+4) u)
    (List.mem_range.mpr (Nat.lt_succ_of_le (cota_peso _ _))))).2 (g (Nat.le_refl _))
  unfold Cuenta at eu
  rw [eq] at eu
  have mu := menor u (h+4)
  rw [eq] at mu
  constructor
  · unfold llegada
    rw [← p]
    apply Nat.div_eq_of_lt_le
    · rw [ek] at mu
      rw [show k*(18*3^peso (h+4) u)=3^peso (h+4) u*(18*k) by ac_rfl]
      exact mu
    apply Nat.lt_of_mul_lt_mul_left (a:=1000*9)
    calc
      _ = 1000*9*2^(h+4)*(iterar h n+1) := by ac_rfl
      _ ≤ _ := eu
      _ < 3^peso (h+4) u * (1000*9*((k+1)*18)) := by
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
        omega
      _ = _ := by ac_rfl
  intro hh
  have en := extender topes.1 hh (s:=0) (by omega)
    (by simp [Cuenta,iterar,peso,normal])
    (fun i hi => piso s an an rfl (by simp) (by simp) hi) (by omega)
  have b := List.all_eq_true.mp topes.2 h (List.mem_range.mpr (by omega))
  have f1 := (of_decide_eq_true (List.all_eq_true.mp b (peso h n)
    (List.mem_range.mpr (Nat.lt_succ_of_le (cota_peso _ _))))).1 hh
  have f2 := f.2 (by omega)
  have mn := menor n h
  unfold Cuenta at en
  rw [c1,c2] at mu eu
  have pos : 0<3^peso h n := Nat.pow_pos (by decide)
  have upper : 9000*(u+1)≤16*(1000*(n+1)+normal (h-peso h n)) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 1000*(9*3^peso h n*(u+1)) := by rw [show 9000=1000*9 by decide]; ac_rfl
      _ ≤ 1000*(16*2^h*(iterar h n+1)) := Nat.mul_le_mul_left _ mu
      _ = 16*(1000*1*2^h*(iterar h n+1)) := by ac_rfl
      _ ≤ 16*(3^peso h n*(1000*1*(n+1)+normal (h-peso h n))) := Nat.mul_le_mul_left _ en
      _ = _ := by rw [Nat.mul_one]; ac_rfl
  have lower : 16000*(n+1)≤9000*(u+1)+rival (h+4-peso (h+4) u) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<9)
    calc
      _ = 1000*9*16*(3^peso h n*(n+1)) := by rw [show 16000=1000*16 by decide]; ac_rfl
      _ ≤ 1000*9*16*(2^h*(iterar h n+1)) := Nat.mul_le_mul_left _ mn
      _ = 1000*9*(16*2^h)*(iterar h n+1) := by ac_rfl
      _ ≤ 9*3^peso h n*(1000*9*(u+1)+rival (h+4-peso (h+4) u)) := eu
      _ = _ := by rw [Nat.mul_assoc 9]
  unfold inicio
  omega

theorem suficiente (t : h≤62) (s : 100*(peso h n+1)≤n) : Predice n h := by
  rintro ⟨m,j,pos,mn,e,pe⟩ libre
  obtain ⟨u,_,r,eq,p,au⟩ := apertura s libre pos mn e pe
  have an : Alto n h n := alto (by omega) libre rfl (by omega)
  obtain ⟨k,ek,sirve⟩ := divisiones s an eq p au r
  obtain ⟨c,b⟩ := limite t s an eq p au ek
  exact ⟨c.symm ▸ sirve,fun h32 => (b h32).symm ▸ sirve⟩

end RedondeoCuatro
#print axioms RedondeoCuatro.suficiente
