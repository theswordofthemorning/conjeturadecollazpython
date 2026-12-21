import UltimosAltos
set_option exponentiation.threshold 1200
set_option maxRecDepth 4096

/- Codex B. Las reuniones de reloj libre que escapan a una selección
   periódica se cargan a dos listas explícitas, con un único piso de peso. -/
namespace CodexBNatural
open Salidas Reinicios PrecioNatural UltimosAltos

def perfil (k z : Nat) : Prop := ∀ i≤k, 2^i ≤ 2*3^peso i z

theorem suficiente {k X z : Nat} (h : 2^k*k<X) (c : z≤2*X)
    (a : ∀ i≤k, 0<i → X≤iterar i z) : perfil k z := by
  have kx : k≤X := by
    have := Nat.mul_le_mul_right k (Nat.two_pow_pos k)
    rw [Nat.one_mul] at this
    omega
  intro i hi
  by_cases q : i=0
  · subst i; simp [peso]
  have b:=UltimosAltos.techo (X:=X) (C:=2) (z:=z) (i:=i) (by omega)
    (by decide) c (by omega) (fun j l=>a j (by omega))
  have m:=Nat.mul_le_mul_left (2^i) (a i hi (by omega))
  apply Nat.le_of_not_gt
  intro f
  have r:=Nat.pow_le_pow_right (by decide : 0<2) hi
  have s : 2*3^peso i z*i<X :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) hi) h
  have p:=Nat.mul_le_mul_right X f
  rw [Nat.succ_mul] at p
  have u:=Nat.mul_le_mul_left (3^peso i z) c
  rw [Nat.mul_add,Nat.mul_left_comm (3^peso i z) 2 i] at b
  rw [Nat.mul_left_comm (3^peso i z) 2 X] at u
  rw [Nat.mul_assoc 2 (3^peso i z)] at s p
  omega

def encontro (n x : Nat) : Prop :=
  ∃ j≤n, ∃ y d, 0<y ∧ y<x ∧ iterar d y=iterar j x

theorem llegada {n x : Nat} (f : encontro n x) :
    ∃ d y, 0<y ∧ y<x ∧ iterar d y=iterar n x ∧ ∀ i≤d, 0<i → x≤iterar i y := by
  obtain ⟨j,h,y,d,p,l,e⟩:=f
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le h
  have z : IntervaloVisita.llega x (iterar (j+a) x) (d+a) (d+a) y :=
    ⟨p,l,by rw [sumar,sumar j a x,e],UltimoImpar.tope _ _⟩
  obtain ⟨m,_,b,c,v⟩:=IntervaloVisita.elegir z
  exact ⟨m,b,c.1,c.2.1,c.2.2.1,IntervaloVisita.altura c v⟩

theorem reparto {X k n u : Nat} {xs chicos grandes : List Nat}
    (kp : 0<k) (h : n≤k) (p : 2^k<2*(2^n*3^u)) (g : 2^n*3^u*(k+1)≤X)
    (t : 2^k*k<X)
    (c : ∀ z, 0<z → z<2*X → perfil k z → z∈chicos)
    (l : ∀ z, X≤z → z<2*X → perfil k z → z∈grandes)
    (d : xs.Nodup)
    (a : ∀ x∈xs, X≤x ∧ x<2*X ∧ abierta n u x ∧ encontro n x) :
    xs.length ≤ grandes.length+chicos.length*(k-n) := by
  obtain ⟨b,b1,b2⟩:=UltimosAltos.union X (k-n) (chicos.map (iterar k))
  rw [List.length_map] at b1
  apply Nat.le_trans (m:=(grandes.map (iterar n)++b).length)
  · refine FranjaPalabras.inyectar xs _ (iterar n) d ?_ ?_
    · intro x hx
      obtain ⟨ax,xx,ab,enc⟩:=a x hx
      obtain ⟨m,y,yp,yx,e,al⟩:=llegada enc
      have km : k<m := Nat.lt_of_not_ge (fun q=>
        PrecioNatural.corta h p (Nat.le_trans g ax) ab m q y yp yx e)
      apply List.mem_append.mpr
      by_cases sigue : tramo X (iterar n x) (k-n)
      · left
        have ruta : ∀ i≤k, 0<i → X≤iterar i x := by
          intro i hi _
          by_cases s : i≤n
          · apply Nat.le_trans ax
            apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
            exact Nat.le_trans (Nat.mul_le_mul_right x (ab.1 i s)) (GiroMinimo.piso i x)
          obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (show n≤i by omega)
          rw [sumar]
          exact sigue b (by omega)
        exact List.mem_map.mpr ⟨x,l x ax xx (suficiente t (by omega) ruta),rfl⟩
      right
      have sel:=c y yp (by omega)
        (suficiente t (by omega) (fun i li gi=>Nat.le_trans ax (al i (by omega) gi)))
      have alto : tramo X (iterar k y) (m-k) := by
        intro i hi
        rw [←sumar]
        exact Nat.le_trans ax (al (k+i) (by omega) (by omega))
      have r : iterar (m-k) (iterar k y)=iterar n x := by
        rw [←sumar,Nat.add_sub_of_le (Nat.le_of_lt km),e]
      rw [←r] at sigue ⊢
      exact b2 _ (List.mem_map.mpr ⟨y,sel,rfl⟩) (m-k) alto sigue
    intro x hx y hy e
    exact PrecioNatural.inyectiva h p (Nat.le_trans g (a x hx).1)
      (Nat.le_trans g (a y hy).1) (a x hx).2.2.1 (a y hy).2.2.1 e
  rw [List.length_append,List.length_map]
  omega

def X0 : Nat := 1007*6^389

theorem ventana :
    389≤1005 ∧ 2^1005<2*(2^389*3^389) ∧
    2^389*3^389*(1005+1)≤X0 ∧ 2^1005*1005<X0 := by decide +kernel

theorem resto {k z : Nat} (a : perfil k z) : perfil k (z%2^k) := by
  intro i hi
  have m:=a i hi
  obtain ⟨u,t⟩:=Nat.exists_eq_add_of_le hi
  have eq : z%2^k+2^i*(2^u*(z/2^k))=z := by
    rw [←Nat.mul_assoc (2^i),←Nat.pow_add,←t,Nat.mod_add_div]
  have r:=(alzar i (z%2^k) (2^u*(z/2^k))).2
  rw [eq] at r
  rw [←r]
  exact m

def elevar (k q : Nat) (p : List Nat) : List Nat :=
  p.flatMap fun r => (List.range q).map fun t=> r+2^k*t

theorem tamano (k q : Nat) (p : List Nat) :
    (elevar k q p).length=p.length*q := by
  induction p with
  | nil => simp [elevar]
  | cons x p ih =>
    unfold elevar at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

theorem enLista {k q z : Nat} {p : List Nat}
    (c : ∀ r<2^k, perfil k r → r∈p) (a : perfil k z) (b : z<q*2^k) :
    z∈elevar k q p := by
  exact List.mem_flatMap.mpr ⟨z%2^k,c _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (resto a),
    List.mem_map.mpr ⟨z/2^k,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr b),
    Nat.mod_add_div _ _⟩⟩

def N0 : Nat :=
  269499513647060103651808378874454582395216938861887814942127256138232749842534804096728075910705632003271764432527914961375971236962357718163316427520209821724472709498146878614935665848579761578612636862581290342151770054600273826322739199470940369259461213342222154537887806185333200

theorem numeros :
    2*X0≤2950*2^1005 ∧
    10^12*589824*(N0*2950*617)<573*X0 := by decide +kernel

/-- Las dos hipótesis sobre p son el recuento de palabras externo. -/
theorem costo {p xs : List Nat} (cp : ∀ z<2^1005, perfil 1005 z → z∈p)
    (np : p.length≤N0) (d : xs.Nodup)
    (a : ∀ x∈xs, X0≤x ∧ x<2*X0 ∧ abierta 389 389 x ∧ encontro 389 x) :
    10^12*589824*xs.length<573*X0 := by
  have h : ∀ z, z<2*X0 → perfil 1005 z → z∈elevar 1005 2950 p :=
    fun _ b r=> enLista cp r (Nat.lt_of_lt_of_le b numeros.1)
  have t:=reparto (by decide : 0<1005) ventana.1 ventana.2.1 ventana.2.2.1
    ventana.2.2.2 (fun z _ => h z) (fun z _ => h z) d a
  rw [tamano] at t
  apply Nat.lt_of_le_of_lt _ numeros.2
  apply Nat.mul_le_mul_left
  apply Nat.le_trans t
  have v:=Nat.mul_le_mul_right 2950 np
  rw [show (617:Nat)=1005-389+1 by decide,@Nat.mul_succ (N0*2950) (1005-389),Nat.add_comm (N0*2950*(1005-389))]
  exact Nat.add_le_add v (Nat.mul_le_mul_right _ v)

theorem separar (p : Nat → Bool) (a : List Nat) :
    (a.filter p).length+(a.filter (fun x=> !p x)).length=a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases e:p x <;> simp [e] <;> omega

/-- La última hipótesis adicional es la reserva obtenida por el recuento
    de bandas. El socio positivo tiene aquí reloj arbitrario. -/
theorem naturales {p xs : List Nat} (cp : ∀ z<2^1005, perfil 1005 z → z∈p)
    (np : p.length≤N0) (d : xs.Nodup)
    (a : ∀ x∈xs, X0≤x ∧ x<2*X0 ∧ abierta 389 389 x)
    (cantidad : 101194*X0≤10^12*589824*xs.length) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ y∈ys, y∈xs ∧ ¬encontro 389 y) ∧
      100621*X0<10^12*589824*ys.length := by
  classical
  let f (x : Nat) := decide (encontro 389 x)
  have t:=costo (xs:=xs.filter f) cp np (d.sublist List.filter_sublist) (by
    intro x hx
    have u:=List.mem_filter.mp hx
    obtain ⟨i,j,k⟩:=a x u.1
    exact ⟨i,j,k,of_decide_eq_true u.2⟩)
  refine ⟨xs.filter (fun x=> !f x),d.sublist List.filter_sublist,?_,?_⟩
  · intro y hy
    have v:=List.mem_filter.mp hy
    refine ⟨v.1,?_⟩
    have e:=v.2
    simp [f] at e
    exact e
  have s:=separar f xs
  omega

#print axioms suficiente
#print axioms llegada
#print axioms reparto
#print axioms ventana
#print axioms resto
#print axioms costo
#print axioms naturales
end CodexBNatural
