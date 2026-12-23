import CodexBNueveCopias

/- Codex B · Toda V es el encuentro en tres pasos de dos vecinos.
   Si la V es mayor que 4, es su primer encuentro incluso con fechas
   independientes. Enlazamos dos de esas pruebas con R10. -/
namespace CodexBParejaDeCadaV
open IgualdadIdentitaria CodexBVRepetidas CodexBPrimeraV CodexBVertice CodexBOchoPasos
variable {i j n v x y : ℕ}

def par (n : ℕ) := 8*n+4

theorem izquierda (n : ℕ) :
    camino 0 (par n)=8*n+4 ∧ camino 1 (par n)=4*n+2 ∧
    camino 2 (par n)=2*n+1 ∧ camino 3 (par n)=V n := by
  have a : camino 1 (par n)=4*n+2 := by
    change paso (8*n+4)=_
    rw [paso_par (by omega)]
    omega
  have b : camino 2 (par n)=2*n+1 := by
    change paso (camino 1 (par n))=_
    rw [a,paso_par (by omega)]
    omega
  refine ⟨rfl,a,b,?_⟩
  change paso (camino 2 (par n))=_
  rw [b,paso_impar (by omega),V]
  omega

theorem derecha (n : ℕ) :
    camino 0 (par n+1)=8*n+5 ∧ camino 1 (par n+1)=4*V n ∧
    camino 2 (par n+1)=2*V n ∧ camino 3 (par n+1)=V n := by
  have a : camino 1 (par n+1)=4*V n := by
    change paso (8*n+4+1)=_
    rw [paso_impar (by omega),V]
    omega
  have b : camino 2 (par n+1)=2*V n := by
    change paso (camino 1 (par n+1))=_
    rw [a,paso_par (by omega)]
    omega
  refine ⟨rfl,a,b,?_⟩
  change paso (camino 2 (par n+1))=_
  rw [b,paso_par (by omega)]
  omega

theorem encuentro (n : ℕ) :
    camino 3 (par n)=V n ∧ camino 3 (par n+1)=V n :=
  ⟨(izquierda n).2.2.2,(derecha n).2.2.2⟩

theorem primera (p : 0<n) : Unico (par n) (par n+1) 3 3 := by
  obtain ⟨a,b,c,d⟩ := izquierda n
  obtain ⟨e,f,g,h⟩ := derecha n
  have l : Brazo (V n) (2*n+1) (par n) 2 := by
    refine ⟨c,?_,fun i q=>?_⟩
    · rw [paso_impar (by omega),V];omega
    unfold V at *
    interval_cases i <;> omega
  have r : Brazo (V n) (2*V n) (par n+1) 2 := by
    refine ⟨g,?_,fun i q=>?_⟩
    · rw [paso_par (by omega)];omega
    unfold V at *
    interval_cases i <;> omega
  exact CodexBPrimeraV.primera l r (by unfold V;omega)

theorem cada (v : ℕ) (a : EsV v) (l : 4<v) :
    ∃ x, v<x ∧ x+1<2*v ∧ camino 3 x=v ∧ camino 3 (x+1)=v ∧ Unico x (x+1) 3 3 := by
  unfold EsV at a
  have h : v=V (v/6) := by unfold V;omega
  have k := encuentro (v/6)
  rw [←h] at k
  exact ⟨par (v/6),by unfold par;omega,by unfold par;omega,k.1,k.2,primera (by omega)⟩

theorem reduce (n z : ℕ) : (Identicos (par n) z ∧ Identicos (par n+1) z) ↔
    Identicos (V n) z := by
  have r : Identicos (par n) (V n) := ⟨3,0,(encuentro n).1⟩
  have s : Identicos (par n+1) (V n) := ⟨3,0,(encuentro n).2⟩
  exact ⟨fun a=>identicos_trans (identicos_symm r) a.1,fun b=>
    ⟨identicos_trans r b,identicos_trans s b⟩⟩

theorem cuatro (q : ℕ) :
    let x := 512*q+196
    camino 3 x=A q ∧ camino 3 (x+1)=A q ∧ Unico x (x+1) 3 3 ∧
    camino 3 (x+8)=B q ∧ camino 3 (x+9)=B q ∧ Unico (x+8) (x+9) 3 3 ∧
    Unico (A q) (B q) 8 8 ∧
    ∀ y ∈ [x,x+1,x+8,x+9], camino 11 y=centro q := by
  let x := 512*q+196
  have s : par (64*q+24)=x := by unfold par x;omega
  have t : par (64*q+24+1)=x+8 := by unfold par x;omega
  obtain ⟨a,b,_⟩ := seguidas q
  have u := encuentro (64*q+24)
  have w := encuentro (64*q+24+1)
  have g := primera (show 0<64*q+24 by omega)
  have h := primera (show 0<64*q+24+1 by omega)
  rw [s,←a] at u
  rw [t,←b] at w
  rw [s] at g
  rw [t] at h
  obtain ⟨m,n,f⟩ := ocho q
  refine ⟨u.1,u.2,g,w.1,w.2,h,f,?_⟩
  intro y l
  change y∈[x,x+1,x+8,x+9] at l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  refine (camino_suma 3 8 y).trans ?_
  rcases l with rfl|rfl|rfl|rfl
  · exact (congrArg (camino 8) u.1).trans m
  · exact (congrArg (camino 8) u.2).trans m
  · exact (congrArg (camino 8) w.1).trans n
  exact (congrArg (camino 8) w.2).trans n

end CodexBParejaDeCadaV
#print axioms CodexBParejaDeCadaV.encuentro
#print axioms CodexBParejaDeCadaV.primera
#print axioms CodexBParejaDeCadaV.cada
#print axioms CodexBParejaDeCadaV.reduce
#print axioms CodexBParejaDeCadaV.cuatro
