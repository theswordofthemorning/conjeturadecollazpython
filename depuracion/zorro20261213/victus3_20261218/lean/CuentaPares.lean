import CuatroImpares

/-! La coordenada x+1 elimina el sumando del paso impar.
El paso par consume crédito 2^i/3^v. Los dos arreglos almacenan
cotas superiores acumuladas en milésimas. -/
namespace CuentaPares
open Salidas Reinicios FechaImpar CuatroImpares
set_option maxHeartbeats 20000000

variable {n h i j v x a b H r : Nat}

theorem piso (hn : 100*(peso h n+1)≤n) (an : Alto n h n)
    (ax : Alto n j x) (eq : iterar j x=iterar h n)
    (wa : 3^peso j x=a*3^peso h n) (hb : 2^j=b*2^h) (li : i≤j) :
    100*a*2^i ≤ 101*b*3^peso i x := by
  have rem := Precio.inferior (j-i) (iterar i x)
  rw [← sumar,Nat.add_sub_of_le li,eq] at rem
  have w := junta i (j-i) x
  rw [Nat.add_sub_of_le li] at w
  have an' := superior an (by omega)
  have key : 3^peso j x * 2^i * n ≤ b * 3^peso i x * (3^peso h n * (n+peso h n)) := by
    calc
      _ = 3^peso i x * 2^i * (3^peso (j-i) (iterar i x) * n) := by
        rw [w,Nat.pow_add]
        ac_rfl
      _ ≤ 3^peso i x * 2^i * (2^(j-i) * iterar h n) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (ax i li)) rem)
      _ = 3^peso i x * (2^j * iterar h n) := by
        rw [Nat.mul_assoc,←Nat.mul_assoc (2^i),←Nat.pow_add,Nat.add_sub_of_le li]
      _ = b * 3^peso i x * (2^h * iterar h n) := by rw [hb]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ an'
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=peso h n)) (show 0<n by omega))
  calc
    _ = 100*(3^peso j x * 2^i * n) := by rw [wa]; ac_rfl
    _ ≤ 100*(b * 3^peso i x * (3^peso h n * (n+peso h n))) := Nat.mul_le_mul_left _ key
    _ = b * 3^peso i x * 3^peso h n * (100*(n+peso h n)) := by ac_rfl
    _ ≤ b * 3^peso i x * 3^peso h n * (101*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

abbrev Credito := Nat → Nat

def dentro (a b H r : Nat) (f : Credito) : Bool :=
  (List.range H).all fun i =>
    (List.range (i+1)).all fun v =>
      decide (r≤i-v → 100*a*2^(i+1)≤101*b*3^v →
        1000*a*2^i + 3^v * f (i-v) ≤ 3^v * f (i+1-v))

def Cuenta (a : Nat) (f : Credito) (x i : Nat) : Prop :=
  1000*a*2^i*(iterar i x + 1) ≤ 3^peso i x * (1000*a*(x+1)+f (i-peso i x))

theorem paso {f : Credito} (ok : dentro a b H r f=true)
    (lim : i<H) (inicio : r≤i-peso i x) (antes : Cuenta a f x i)
    (d : 100*a*2^(i+1)≤101*b*3^peso (i+1) x) :
    r≤i+1-peso (i+1) x ∧ Cuenta a f x (i+1) := by
  unfold Cuenta at *
  rw [peso_ultimo] at d
  rw [ultimo,peso_ultimo]
  have c := cota_peso i x
  rcases Nat.mod_two_eq_zero_or_one (iterar i x) with e|e
  · simp only [e,Nat.add_zero] at d ⊢
    have g := List.all_eq_true.mp ok i (List.mem_range.mpr lim)
    have u := List.all_eq_true.mp g (peso i x) (List.mem_range.mpr (by omega))
    have t : 2*(T (iterar i x)+1) = (iterar i x+1)+1 := by
      unfold T
      rw [if_pos e]
      omega
    have s := of_decide_eq_true u inicio d
    constructor
    · omega
    rw [Nat.pow_succ,←Nat.mul_assoc (1000*a),Nat.mul_assoc _ 2,t,
        Nat.mul_add _ (iterar i x + 1), Nat.mul_one, Nat.mul_add (3^peso i x)]
    rw [Nat.mul_add (3^peso i x)] at antes
    omega
  · rw [e,show i+1-(peso i x+1)=i-peso i x by omega]
    have t : 2*(T (iterar i x)+1) = 3*(iterar i x+1) := by
      unfold T
      rw [if_neg (by omega)]
      omega
    refine ⟨inicio, ?_⟩
    rw [Nat.pow_succ 2,←Nat.mul_assoc (1000*a),Nat.mul_assoc _ 2,t,
        Nat.pow_succ 3,Nat.mul_left_comm _ 3,Nat.mul_comm (3^peso i x) 3,Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left 3 antes

theorem extender {f : Credito} {s : Nat} (ok : dentro a b H r f=true)
    (lim : j≤H) (inicio : r≤s-peso s x) (base : Cuenta a f x s)
    (d : ∀ i, i≤j → 100*a*2^i≤101*b*3^peso i x) (sj : s≤j) : Cuenta a f x j := by
  suffices ∀ i, s≤i → i≤j → r≤i-peso i x ∧ Cuenta a f x i from
    (this j sj (Nat.le_refl _)).2
  intro i li lj
  induction i with
  | zero =>
    have hs : s=0 := by omega
    rw [← hs]
    exact ⟨inicio,base⟩
  | succ i ih =>
    by_cases g : s=i+1
    · rw [← g]
      exact ⟨inicio,base⟩
    have t := ih (by omega) (by omega)
    exact paso ok (by omega) t.1 t.2 (d _ lj)


def origen : Credito := fun e =>
  [0,0,0,0,0,631,1001,1495,1934,2324,2671,3133,3544,3909,4396,4829,
   5214,5556,6012,6418,6779,7260,7687,8067,8405,8855,9255,9611,10085,
   10506,10881,11380,11824,12219,12570,13038,13454,13824,14317,14755,
   15144,15490,15951][e]?.getD 0

def rival : Credito := fun e =>
  [0,6000,14000,21120,27456,33088,40592,47264,53184,61088,68112,74352,
   79904,87296,93872,99712,107504,114432,120592,126064,133360,139856,
   145632,153328,160160,166240,171648,178848,185248,190944,198528,205264,
   211264,219248,226352,232672,238288,245776,252432,258352,266240,273248,
   279472,285008,292384][e]?.getD 0

theorem cotas :
    dentro 1 1 116 5 origen=true ∧ dentro 9 16 120 0 rival=true ∧
    (List.range 121).all (fun e => decide (origen e≤15951 ∧ rival e≤292384))=true := by
  decide +kernel
end CuentaPares
#print axioms CuentaPares.piso
#print axioms CuentaPares.extender
#print axioms CuentaPares.cotas
